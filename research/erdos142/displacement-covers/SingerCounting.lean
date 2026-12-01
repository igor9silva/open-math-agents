import PerfectLift

/-! A difference cover attaining the pair-counting bound is perfect. -/
namespace ParallelTriples.Singer
open Finset ParallelTriples.Patterns

theorem perfect_of_tight_cover {v : ℕ} [NeZero v] {P : Finset (ZMod v)}
    (cover : ∀ d : ZMod v, d ≠ 0 → ∃ x ∈ P, x + d ∈ P)
    (bound : P.card * (P.card - 1) ≤ v - 1) : Perfect P := by
  classical
  let δ : ZMod v × ZMod v → ZMod v := fun t => t.2 - t.1
  have full : P.offDiag.image δ = univ.erase 0 := by
    ext d
    constructor
    · intro hd
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hd
      exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp hxy).2.2.symm, mem_univ _⟩
    · intro hd
      have nz := (mem_erase.mp hd).1
      obtain ⟨x, hx, hy⟩ := cover d nz
      exact mem_image.mpr ⟨(x, x+d), mem_offDiag.mpr ⟨hx, hy, by simpa using nz⟩,
        by simp [δ]⟩
  have inj : Set.InjOn δ P.offDiag := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [full, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, offDiag_card]
    simpa [Nat.mul_sub, Nat.mul_one] using bound
  intro d hd
  obtain ⟨x, hx, hy⟩ := cover d hd
  refine ⟨x, ⟨hx, hy⟩, ?_⟩
  rintro y ⟨hy₀, hy₁⟩
  have pair_eq := inj (x₁ := (y, y+d)) (x₂ := (x, x+d))
    (mem_offDiag.mpr ⟨hy₀, hy₁, by simpa using hd⟩)
    (mem_offDiag.mpr ⟨hx, hy, by simpa using hd⟩) (by simp [δ])
  exact congrArg Prod.fst pair_eq

#print axioms perfect_of_tight_cover
end ParallelTriples.Singer
