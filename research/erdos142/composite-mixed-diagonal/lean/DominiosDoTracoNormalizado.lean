import OpcoesDeUmTracoReal

/-! Translate the first column of a nonempty singleton run to the last
column k. Enumerating this one initial state suffices. Translating each
completed trace back recovers the actual hole masks. -/
namespace Erdos142CompositeFinite
open Finset Erdos142MissingSites Erdos142PrimeRigidity Erdos142DomainProof
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000

def translatedColumns (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m+1 =>
    (traceOptions k (m+1) k m [k]).flatMap fun cs =>
      ((List.range k).filter (fun s => cs.all (fun c => decide (s<c)))).map
        (fun s => cs.map (fun c => c-s))

def translatedDomain (k u L : ℕ) : Domain :=
  (translatedColumns k L).map (fun cs => siteMask (traceSites k u cs))

def family (k R w a b : ℕ) : Family :=
  let run := translatedDomain k
  let row := fun i t => severalDomain k i k t
  let tail := fun t => severalDomain k R w t
  if a=R then [run 0 R,tail 2]
  else if a=b then [run 0 a,row a 3,run (a+1) (R-(a+1)),tail 0]
  else if b=R then [run 0 a,row a 2,run (a+1) (R-(a+1)),tail 1]
  else [run 0 a,row a 2,run (a+1) (b-(a+1)),row b 2,run (b+1) (R-(b+1)),tail 0]

theorem real_columns {k N u L : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (kp : 0<k) (small : L≤k) (room : (u+L)*k ≤ N) (hit : hits k N H)
    (run : SingletonRun k u L H col) : (List.range L).map col ∈ translatedColumns k L := by
  cases L with
  | zero => simp [translatedColumns]
  | succ m =>
    let L:=m+1
    let s:=k-col 0
    let f:=fun i => col i+s
    have tr:=run_trace kp room hit run
    have zero := run.columns 0 (by omega)
    have start : f 0=k := by dsimp only [f,s];omega
    have init : reversedTrace f 1=[k] := by simp [reversedTrace,start]
    have extend (fuel j : ℕ) (sum : j+fuel=L) :
        (List.range L).map f ∈ traceOptions k L k fuel (reversedTrace f j) := by
      induction fuel generalizing j with
      | zero =>
        have same : j=L := by omega
        simp [traceOptions,reversedTrace,same]
      | succ left ih =>
        have jl : j<L := by omega
        have lo := (run.columns j jl).1
        have down := tr.decreasing 0 j (Nat.zero_le _) jl
        have upper : f j ≤ (reversedTrace f j).headD k := by
          cases j with
          | zero => simp [reversedTrace,start]
          | succ j =>
            rw [reversed_succ,List.headD_cons]
            exact Nat.add_le_add_right (tr.decreasing j (j+1) (by omega) jl) s
        have accept : appendOK k L k (f j) (reversedTrace f j)=true := by
          apply Bool.and_eq_true_iff.mpr
          constructor
          · apply List.all_eq_true.mpr;intro t ht
            have tj := List.mem_range.mp ht
            simp only [reversedTrace,List.length_reverse,List.length_map,List.length_range] at tj
            rw [reversed_at f tj]
            have pair := actual_pair_ok kp room hit run (i:=j-1-t) (k:=t+1) (by omega) (by omega)
            rw [show j-1-t+(t+1)=j by omega] at pair
            simpa only [f,Nat.add_sub_add_right] using pair
          · have short : (reversedTrace f j).length<k := by
              simp only [reversedTrace,List.length_reverse,List.length_map,List.length_range];dsimp only [L] at jl;omega
            simp [short]
        rw [traceOptions];apply List.mem_flatMap.mpr
        refine ⟨f j-1,List.mem_range.mpr (by dsimp only [f] at *;omega),?_⟩
        rw [show f j-1+1=f j by dsimp only [f];omega,accept,if_pos rfl,←reversed_succ]
        exact ih (j+1) (by omega)
    let cs:=(List.range L).map f
    have norm : cs∈traceOptions k L k m [k] := init ▸ extend m 1 (by dsimp [L];omega)
    apply List.mem_flatMap.mpr
    refine ⟨cs,norm,List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨List.mem_range.mpr (by dsimp only [s];omega),?_⟩,?_⟩⟩
    · apply List.all_eq_true.mpr
      intro c mem
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp mem
      have low:=(run.columns i (List.mem_range.mp hi)).1
      exact decide_eq_true (by dsimp only [f];omega)
    · simp [cs,f,L,List.map_map,Function.comp_def]

theorem single_option {k R w u L : ℕ} {H : Finset ℕ} (kp : 0<k) (length : L ≤ k)
    (bound : u+L ≤ R) (hit : hits k (R*k+w) H)
    (one : ∀ i,i<L → (rowHoles k (u+i) H).card=1) :
    ∃ z∈translatedDomain k u L,∀ y∈H,1 ≤ y → u ≤ row k y → row k y < u+L → z.testBit y=true := by
  obtain ⟨col,r⟩ := singleton_run_choice one
  have fits := (Nat.mul_le_mul_right k bound).trans (Nat.le_add_right (R*k) w)
  let cols := (List.range L).map col
  have yes := real_columns kp length fits hit r
  refine ⟨_,List.mem_map.mpr ⟨cols,yes,rfl⟩,?_⟩
  intro y hy y1 low high
  let i := row k y-u
  have small : i<L := by dsimp [i];omega
  have rr : u+i=row k y := by dsimp only [i];omega
  have rel := (row_iff (i:=u+i) kp y1).mp rr.symm
  have m : y∈rowHoles k (u+i) H := mem_inter.mpr ⟨hy,mem_Icc.mpr rel⟩
  rw [r.unique i small] at m
  have loc := mem_singleton.mp m
  apply site_bit;apply List.mem_map.mpr
  have len : cols.length=L := by simp [cols]
  refine ⟨i,List.mem_range.mpr (by omega),?_⟩
  have it : i<cols.length := by omega
  rw [getElem!_pos cols i it]
  simpa [cols] using loc.symm

#print axioms real_columns
#print axioms single_option
end Erdos142CompositeFinite
