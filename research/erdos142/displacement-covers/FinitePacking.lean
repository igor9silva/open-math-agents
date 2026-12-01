import LinearHost

namespace ParallelTriples.Menus
open Finset ParallelTriples.Patterns ParallelTriples.Comparison

theorem packed_width (W k : ℕ) : packedWidth W k + 1 ≤ 3^k*(W+1) := by
  induction k with
  | zero => simp [packedWidth]
  | succ k ih =>
    rw [packedWidth, pow_succ]
    nlinarith

/-- Pack a finite family by translations while charging only for the sites
in the pieces themselves. -/
theorem finite_packing {I : Type*} [Fintype I] [Nonempty I] {W n : ℕ}
    (f : I → Finset ℕ) (safe : ∀ i, Free (f i)) (small : ∀ i, (f i).card ≤ n)
    (width : ∀ i, ∀ j ∈ f i, j ≤ W) :
    ∃ B : Finset ℕ, Free B ∧ B.card ≤ Fintype.card I * n ∧
      (∀ j ∈ B, j ≤ 3^(Fintype.card I)*(W+1)) ∧ ∀ i, containsShift B (f i) := by
  classical
  let e := Fintype.equivFin I
  let k := Fintype.card I
  have positive : 0 < k := Fintype.card_pos
  let idx (j : ℕ) : I := e.symm ⟨j%k, Nat.mod_lt _ positive⟩
  obtain ⟨D, freeD, span, copies⟩ := pack W k (fun j => f (idx j))
    (fun j _ => safe (idx j)) (fun j _ => width (idx j))
  have lift (i : I) : containsShift D (f i) := by
    have short : (e i).val < 2^k := (e i).isLt.trans (Nat.lt_two_pow_self)
    have h := copies _ short
    have eq : idx (e i).val = i := by
      change e.symm _ = i
      apply e.symm_apply_eq.mpr
      exact Fin.ext (Nat.mod_eq_of_lt (e i).isLt)
    rwa [eq] at h
  choose a inc using lift
  let part (i : I) := (f i).image fun j => a i+j
  let B := univ.biUnion part
  have sub : B ⊆ D := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact inc i j hj
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro x h hp hits
    exact freeD x h hp ⟨sub hits.1,sub hits.2.1,sub hits.2.2.1,sub hits.2.2.2⟩
  · calc
      B.card ≤ ∑ i : I, (part i).card := card_biUnion_le
      _ ≤ ∑ _i : I, n := sum_le_sum fun i _ => card_image_le.trans (small i)
      _ = Fintype.card I * n := by simp
  · intro j hj
    have := span j (sub hj)
    have := packed_width W k
    change j ≤ 3^k*(W+1)
    omega
  · intro i
    exact ⟨a i, fun j hj => mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,hj,rfl⟩⟩⟩

#print axioms finite_packing
end ParallelTriples.Menus
