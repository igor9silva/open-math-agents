import SmallWidthSearch

namespace ParallelTriples.Patterns.SmallWidth
open Finset ParallelTriples.Comparison
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def inside (m : ℕ) (D : Finset ℕ) := ∀ j, m.testBit j → j∈D

private theorem join_inside {m t : ℕ} {D : Finset ℕ} (a : inside m D) (b : inside t D) :
    inside (m|||t) D := by
  intro j hj;rw [Nat.testBit_or,Bool.or_eq_true] at hj
  exact hj.elim (a j) (b j)

private theorem single {x : ℕ} {D : Finset ℕ} (hx : x∈D) : inside (2^x) D := by
  intro j hj
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hj; rwa [←hj]

private theorem allowed {m : ℕ} {D : Finset ℕ} (safe : Free D) (sub : inside m D) :
    bad m=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨k,_,flag⟩ := List.any_eq_true.mp yes
  let h:=k+1
  have nz : m &&& (m >>> h) &&& (m >>> (2*h)) &&& (m >>> (3*h)) ≠ 0 := by
    simpa [h] using flag
  obtain ⟨x,hx⟩ := Nat.exists_testBit_of_ne_zero nz
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at hx
  exact safe x h (by dsimp [h];omega) ⟨sub _ hx.1.1.1,sub _ (by simpa [Nat.add_comm] using hx.1.1.2),
    sub _ (by simpa [Nat.add_comm] using hx.1.2),sub _ (by simpa [Nat.add_comm] using hx.2)⟩

private theorem option_from {D : Finset ℕ} (safe : Free D) (short : ∀ j∈D,j≤41)
    {d s x : ℕ} (pos : 0<s) (ss : s≤4) (a : row D s x) (b : row D s (x+d)) :
    ∃ t∈options d,inside t D := by
  have sub : inside (mask s d x) D := join_inside (join_inside (join_inside (join_inside
    (join_inside (single a.1) (single a.2.1)) (single a.2.2)) (single b.1)) (single b.2.1)) (single b.2.2)
  have width := short _ b.2.2
  refine ⟨_,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s,by simp;omega,
    List.mem_map.mpr ⟨x,List.mem_range.mpr (by omega),rfl⟩⟩,by simp [allowed safe sub]⟩,sub⟩

private theorem rejects {D : Finset ℕ} (safe : Free D) (l : List (List ℕ)) (m : ℕ) (sub : inside m D)
    (found : ∀ g∈l,∃ t∈g,inside t D) : blocked l m ≠ true := by
  induction l generalizing m with
  | nil => simp [blocked]
  | cons g rest ih =>
    intro yes
    obtain ⟨t,ht,insideT⟩ := found g (by simp)
    have e := List.all_eq_true.mp yes t ht
    have ok := join_inside sub insideT
    rw [allowed safe ok,Bool.false_or] at e
    exact ih _ ok (fun u hu => found u (List.mem_cons_of_mem _ hu)) e

theorem no_width_41 {D : Finset ℕ} (safe : Free D) (short : ∀ j∈D,j≤41)
    (pairs : ∀ d ∈ Icc 1 4, ∃ s : ℕ, 0<s ∧ s≤4 ∧ ∃ x, row D s x ∧ row D s (x+d)) : False := by
  have supplies (d : ℕ) (ds : d∈Icc 1 4) : ∃ t∈options d, inside t D := by
    obtain ⟨s,p,q,x,h,k⟩ := pairs d ds
    exact option_from safe short p q h k
  apply rejects safe groups 0 (by intro j hj;simp at hj) _ exhausted
  intro g hg
  simp only [groups,List.mem_cons,List.mem_nil_iff,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl <;> apply supplies <;> decide

#print axioms no_width_41
end ParallelTriples.Patterns.SmallWidth
