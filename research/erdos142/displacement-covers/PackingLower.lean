import AllMenus

namespace ParallelTriples.Menus
open Finset ParallelTriples.Patterns

/-- Distinct positive displacements require distinct unordered pairs of sites. -/
theorem pairs_needed {Q : ℕ} {B : Finset ℕ}
    (pairs : ∀ d ∈ Icc 1 Q, ∃ x ∈ B, x+d ∈ B) : Q ≤ B.card.choose 2 := by
  classical
  let gap (T : Finset ℕ) := 2*T.sup id - ∑ x ∈ T, x
  have sub : Icc 1 Q ⊆ (B.powersetCard 2).image gap := by
    intro d hd
    obtain ⟨x, hx, hy⟩ := pairs d hd
    have pos := (mem_Icc.mp hd).1
    have ne : x ≠ x+d := by omega
    refine mem_image.mpr ⟨{x,x+d}, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · exact insert_subset hx (singleton_subset_iff.mpr hy)
    · exact card_pair_eq_two_iff.mpr ne
    · have apart : x ∉ ({x+d} : Finset ℕ) := by simpa only [mem_singleton] using ne
      simp only [gap, sup_insert, sup_singleton, id_eq,
        sup_eq_right.mpr (show x ≤ x+d by omega), sum_insert apart, sum_singleton]
      omega
  have size := (card_le_card sub).trans card_image_le
  simpa [Nat.card_Icc, card_powersetCard] using size

theorem lower_orders {S B : Finset ℕ} {Q : ℕ} (pos : ∀ s ∈ S, 0<s)
    (many : ∀ d ≤ Q, ∃ s ∈ S, ∃ x, row B s x ∧ row B s (x+d)) :
    Q ≤ B.card.choose 2 ∧ ∃ x ∈ B, ∃ y ∈ B, x+Q+2 ≤ y := by
  constructor
  · apply pairs_needed
    intro d hd
    obtain ⟨s, _, x, r, r'⟩ := many d (mem_Icc.mp hd).2
    exact ⟨x, r.1, r'.1⟩
  · obtain ⟨s, hs, x, r, r'⟩ := many Q le_rfl
    have := pos s hs
    exact ⟨x, r.1, x+Q+2*s, r'.2.2, by omega⟩

#print axioms lower_orders
end ParallelTriples.Menus
