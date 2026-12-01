import MenuMarks

/-! Primitive shapes of finite menus with a common forbidden displacement. -/
namespace ParallelTriples.Menus
open Finset ParallelTriples.Patterns

def scale (k : ℕ) (S : Finset ℕ) := S.image (k*·)
def unitShape (S : Finset ℕ) := S.image (fun s => s / S.gcd id)
def sixSteps : Finset ℕ := {3,4,6,8,12,24}
def shapes : Finset (Finset ℕ) := (sixSteps.powerset.erase ∅).image unitShape

theorem gcd_scale (k : ℕ) (S : Finset ℕ) : (scale k S).gcd id = k*S.gcd id := by
  rw [scale, gcd_image]
  change (S.gcd fun x => k*id x) = _
  rw [Finset.gcd_mul_left]
  simp

theorem shape_scale {k : ℕ} (hk : 0<k) (S : Finset ℕ) : unitShape (scale k S) = unitShape S := by
  unfold unitShape
  rw [gcd_scale]
  simp only [scale, image_image]
  apply image_congr
  intro x _
  exact Nat.mul_div_mul_left _ _ hk

theorem recover_shape (S : Finset ℕ) : scale (S.gcd id) (unitShape S) = S := by
  rw [scale, unitShape, image_image]
  convert (image_id (s := S)) using 1
  apply image_congr
  intro x hx
  exact Nat.mul_div_cancel' (gcd_dvd (f := id) hx)

private theorem from_mark {s y : ℕ} (hy : y ∈ marks s) :
    ∃ u ∈ sixSteps, 24*s=y*u := by
  have h := mem_marks.mp hy
  rcases h with h|h|h|h|h|h <;> subst y <;> first
    | exact ⟨24,by decide,by omega⟩
    | exact ⟨12,by decide,by omega⟩
    | exact ⟨8,by decide,by omega⟩
    | exact ⟨6,by decide,by omega⟩
    | exact ⟨4,by decide,by omega⟩
    | exact ⟨3,by decide,by omega⟩

/-- 24 is a common mark on the universal six-step set. All primitive
subsets are finite and can also be audited directly. -/
theorem shape_data : ∀ P ∈ shapes, P.gcd id = 1 ∧ P.Nonempty ∧
    (∀ s ∈ P, 0<s) ∧ ∃ y ∈ Icc 1 24, ∀ s ∈ P, y ∈ marks s := by decide +kernel

theorem shape_count : shapes.card = 46 := by decide +kernel

theorem bad_classification {S : Finset ℕ} (present : S.Nonempty) (pos : ∀ s ∈ S, 0<s) :
    ¬ legal S ↔ ∃ P ∈ shapes, ∃ k : ℕ, 0 < k ∧ scale k P = S := by
  classical
  constructor
  · intro bad
    obtain ⟨y, yp, common⟩ := Classical.not_not.mp (mt (legal_iff_no_common pos).mpr bad)
    let W := sixSteps.filter fun u => ∃ s ∈ S, 24*s=y*u
    have match_sets : scale 24 S = scale y W := by
      ext z
      constructor
      · intro hz
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
        obtain ⟨u, hu, eq⟩ := from_mark (common s hs)
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,s,hs,eq⟩,eq.symm⟩
      · intro hz
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
        obtain ⟨s, hs, eq⟩ := (mem_filter.mp hu).2
        exact mem_image.mpr ⟨s,hs,eq⟩
    obtain ⟨s, hs⟩ := present
    obtain ⟨u, hu, eq⟩ := from_mark (common s hs)
    have nonempty : W.Nonempty := ⟨u, mem_filter.mpr ⟨hu,s,hs,eq⟩⟩
    have shape := congrArg unitShape match_sets
    rw [shape_scale (by decide : 0<24), shape_scale yp] at shape
    have found : unitShape S ∈ shapes :=
      shape ▸ mem_image.mpr ⟨W,mem_erase.mpr ⟨nonempty.ne_empty,mem_powerset.mpr (filter_subset _ _)⟩,rfl⟩
    have gpos : 0<S.gcd id := by
      have positive := pos s hs
      by_contra! h
      have zero : s = 0 := gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h) s hs
      omega
    exact ⟨unitShape S,found,S.gcd id,gpos,recover_shape S⟩
  · rintro ⟨P, hp, k, hk, rfl⟩ good
    obtain ⟨y, hy, common⟩ := (shape_data P hp).2.2.2
    apply (legal_iff_no_common pos).mp good
    refine ⟨k*y, Nat.mul_pos hk (mem_Icc.mp hy).1, ?_⟩
    intro s hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    exact (scale_marks hk).mpr (common a ha)

#print axioms bad_classification
#print axioms shape_count
end ParallelTriples.Menus
