import OpcoesDasFaixas
import CoberturaNaPrimeiraPosicao

/-! Every genuine singleton trace is among the enumerated options. The
finite rejection rules follow from the residue windows and the band cap. -/
namespace Erdos142DomainProof
open Finset Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

def reversedTrace (col : ℕ → ℕ) (k : ℕ) := ((List.range k).map col).reverse

theorem reversed_succ (col : ℕ → ℕ) (k : ℕ) :
    reversedTrace col (k+1)=col k::reversedTrace col k := by simp [reversedTrace,List.range_succ]

theorem reversed_at (col : ℕ → ℕ) {k i : ℕ} (ik : i < k) :
    (reversedTrace col k)[i]! = col (k-1-i) := by
  have len : i < (reversedTrace col k).length := by simpa [reversedTrace] using ik
  rw [getElem!_pos (reversedTrace col k) i len]
  simp [reversedTrace,List.getElem_reverse]

theorem actual_pair_ok {p N u L i k : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0<p) (fits : (u+L)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u L H col)
    (kp : 0<k) (last : i+k<L) : pairOK p L k (col i-col (i+k))=true := by
  have tr := run_trace pp fits hit run
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (tr.divisible i k kp last),List.all_eq_true.mpr ?_⟩
  intro e he;have es := List.mem_range.mp he
  let d := k+e+1
  have dl : d ≤ L := by dsimp [d];omega
  have distinct := run_noncollision pp fits hit run (i:=i) (v:=i+k) (by omega) last (d:=d) (by dsimp [d];omega) dl
  have down := tr.decreasing i (i+k) (by omega) last
  have bound := (tr.bounded i (by omega)).2
  have km := Nat.mul_le_mul_right p (show 1 ≤ k by omega)
  simp only [one_mul] at km
  have shift : (i+k)*p+col (i+k)=(i*p+col i)+(k*p-(col i-col (i+k))) := by rw [Nat.add_mul];omega
  apply bne_iff_ne.mpr
  intro zero
  apply distinct
  change (k*p-(col i-col (i+k)))%d=0 at zero
  rw [shift,Nat.add_mod (i*p+col i) (k*p-(col i-col (i+k))) d,zero,Nat.add_zero,Nat.mod_mod]

theorem real_trace_option {p N u L cap : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0 < p) (fits : (u+L)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u L H col)
    (noFlat : ∀ a,a+cap+1 ≤ L → ¬∀ i,i≤cap → col (a+i)=col (a+cap)) :
    (List.range L).map col ∈ traceOptions p L cap L [] := by
  have tr := run_trace pp fits hit run
  have go (fuel k : ℕ) (sum : k+fuel=L) :
      (List.range L).map col ∈ traceOptions p L cap fuel (reversedTrace col k) := by
    induction fuel generalizing k with
    | zero =>
      have eq : k=L := by omega
      simp [traceOptions,reversedTrace,eq]
    | succ f ih =>
      have kl : k < L := by omega
      obtain ⟨lo,hi⟩ := run.columns k kl
      have up : col k ≤ (reversedTrace col k).headD p := by
        cases k with
        | zero => exact hi
        | succ k => rw [reversed_succ];exact tr.decreasing k (k+1) (by omega) kl
      have ok : appendOK p L cap (col k) (reversedTrace col k)=true := by
        apply Bool.and_eq_true_iff.mpr
        constructor
        · apply List.all_eq_true.mpr;intro i hi
          have ik := List.mem_range.mp hi
          simp only [reversedTrace,List.length_reverse,List.length_map,List.length_range] at ik
          rw [reversed_at col ik]
          have pair := actual_pair_ok pp fits hit run (i:=k-1-i) (k:=i+1) (by omega) (by omega)
          rwa [show k-1-i+(i+1)=k by omega] at pair
        · by_cases short : k < cap
          · simp [reversedTrace,short]
          · apply Bool.or_eq_true_iff.mpr;right
            suffices ne : ¬(List.range cap).all (fun i => (reversedTrace col k)[i]! == col k)=true by simpa using ne
            intro equal_
            apply noFlat (k-cap) (by omega)
            intro i ic
            rw [show k-cap+cap=k by omega]
            by_cases last_ : i=cap
            · rw [last_,show k-cap+cap=k by omega]
            · let t := cap-1-i
              have tc : t<cap := by dsimp [t];omega
              have z := List.all_eq_true.mp equal_ t (List.mem_range.mpr tc)
              rw [reversed_at col (show t<k by omega)] at z
              have e : col (k-1-t)=col k := beq_iff_eq.mp z
              simpa only [show k-1-t=k-cap+i by dsimp only [t];omega] using e
      rw [traceOptions]
      apply List.mem_flatMap.mpr
      refine ⟨col k-1,List.mem_range.mpr (by omega),?_⟩
      rw [show col k-1+1=col k by omega,ok,if_pos rfl,←reversed_succ]
      exact ih (k+1) (by omega)
  exact go L 0 (by omega)

theorem no_flat_actual {p u L cap : ℕ} {H : Finset ℕ} {col : ℕ → ℕ} (prime : p.Prime)
    (pp : 3 ≤ p) (fit : u+L ≤ p-1) (hit : hits p ((p-1)*p+3) H) (budget : H.card ≤ p+1)
    (run : SingletonRun p u L H col) (impossible : cap+1<p → ¬StepCover p (cap+1) 3) :
    ∀ a,a+cap+1 ≤ L → ¬∀ i,i≤cap → col (a+i)=col (a+cap) := by
  intro a al flat
  have small : cap+1<p := by omega
  apply impossible small
  obtain ⟨lo,hi⟩ := run.columns (a+cap) (by omega)
  apply band_step_cover prime (by decide : 1 ≤ 3) pp (by omega) small
    (u:=u+a) (by omega) lo hi hit (by omega)
  intro i ic
  have m := run_site run (i:=a+i) (by omega)
  simpa only [flat i (by omega),Nat.add_assoc] using m

theorem single_option {p u L cap : ℕ} {H : Finset ℕ} (prime : p.Prime)
    (pp : 3 ≤ p) (fit : u+L ≤ p-1) (hit : hits p ((p-1)*p+3) H) (budget : H.card ≤ p+1)
    (one : ∀ i,i<L → (rowHoles p (u+i) H).card=1) (impossible : cap+1<p → ¬StepCover p (cap+1) 3) :
    ∃ z∈singleDomain p cap u L,∀ y∈H,1 ≤ y → u ≤ row p y → row p y < u+L → z.testBit y=true := by
  obtain ⟨col,r⟩ := singleton_run_choice one
  have fits := (Nat.mul_le_mul_right p fit).trans (Nat.le_add_right ((p-1)*p) 3)
  let cols := (List.range L).map col
  have yes := real_trace_option prime.pos fits hit r (no_flat_actual prime pp fit hit budget r impossible)
  refine ⟨_,List.mem_map.mpr ⟨cols,yes,rfl⟩,?_⟩
  intro y hy y1 low high
  let i := row p y-u
  have small : i<L := by dsimp [i];omega
  have rr : u+i=row p y := by dsimp only [i];omega
  have rel := (row_iff (i:=u+i) prime.pos y1).mp rr.symm
  have m : y∈rowHoles p (u+i) H := mem_inter.mpr ⟨hy,mem_Icc.mpr rel⟩
  rw [r.unique i small] at m
  have loc := mem_singleton.mp m
  apply site_bit;apply List.mem_map.mpr
  have len : cols.length=L := by simp [cols]
  refine ⟨i,List.mem_range.mpr (by omega),?_⟩
  have it : i<cols.length := by omega
  rw [getElem!_pos cols i it]
  simpa [cols] using loc.symm

#print axioms single_option
end Erdos142DomainProof
