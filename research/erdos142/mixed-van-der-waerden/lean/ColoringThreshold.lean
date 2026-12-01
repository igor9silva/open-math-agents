import ConjecturaDeMaran

namespace MixedPrimeColorings
open Finset Erdos142MixedPlateau

/-- The color `none` is distinguished. Each of the remaining colors is used at most once. -/
def Avoids (k n : ℕ) {m : ℕ} (color : ℕ → Option (Fin m)) : Prop :=
  (((Icc 1 n).filter (fun x => color x = none) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ∧
  ∀ x ∈ Icc 1 n, ∀ y ∈ Icc 1 n, ∀ i, color x = some i → color y = some i → x = y

theorem exists_coloring_iff {k n m : ℕ} (hk : 1 < k) :
    (∃ color : ℕ → Option (Fin m), Avoids k n color) ↔ holes k n < m + 1 := by
  classical
  rw [holes_are_minimal hk]
  constructor
  · rintro ⟨color, safe, unique⟩
    let S := (Icc 1 n).filter (fun x => color x = none)
    let H := Icc 1 n \ S
    refine ⟨S, filter_subset _ _, safe, ?_⟩
    have assigned (x : H) : ∃ i, color x.val = some i := by
      obtain ⟨inside, other⟩ := mem_sdiff.mp x.property
      cases h : color x.val with
      | none => exact (other (mem_filter.mpr ⟨inside, h⟩)).elim
      | some i => exact ⟨i, rfl⟩
    let f (x : H) := Classical.choose (assigned x)
    have spec (x : H) : color x.val = some (f x) := Classical.choose_spec (assigned x)
    have inj : Function.Injective f := by
      intro x y eq
      apply Subtype.ext
      exact unique _ (mem_sdiff.mp x.property).1 _ (mem_sdiff.mp y.property).1 _
        (spec x) (eq ▸ spec y)
    have bound := Fintype.card_le_of_injective f inj
    have : H.card ≤ m := by simpa using bound
    exact Nat.lt_succ_of_le this
  · rintro ⟨S, inside, safe, count⟩
    let H := Icc 1 n \ S
    have bound : Fintype.card H ≤ m := by
      simpa [H] using (Nat.le_of_lt_succ count)
    let label : H ↪ Fin m := (Fintype.equivFin H).toEmbedding.trans (Fin.castLEEmb bound)
    let color (x : ℕ) : Option (Fin m) := if h : x ∈ H then some (label ⟨x, h⟩) else none
    have fiber : (Icc 1 n).filter (fun x => color x = none) = S := by
      ext x
      by_cases hs : x ∈ S
      · have hi := inside hs
        have h : x ∉ H := fun v => (mem_sdiff.mp v).2 hs
        simp [color, hi, h, hs]
      · by_cases hi : x ∈ Icc 1 n
        · have h : x ∈ H := mem_sdiff.mpr ⟨hi, hs⟩
          simp [color, hi, h, hs]
        · simp [color, hi, hs]
    refine ⟨color, ?_, ?_⟩
    · simpa only [fiber] using safe
    · intro x _ y _ i cx cy
      by_cases hx : x ∈ H
      · by_cases hy : y ∈ H
        · simp [color, hx] at cx
          simp [color, hy] at cy
          exact congrArg Subtype.val (label.injective (cx.trans cy.symm))
        · simp [color, hy] at cy
      · simp [color, hx] at cx

/-- An avoiding coloring of the interval exists precisely below the conjectured endpoint. -/
theorem avoiding_iff_below {p n : ℕ} (prime : Nat.Prime p) (hp : 3 < p) :
    (∃ color : ℕ → Option (Fin (p+1)), Avoids p n color) ↔ n < p * (p-1) + 3 := by
  rw [exists_coloring_iff prime.one_lt]
  have threshold_at_n := threshold (k := p) (c := p+2) (n := n) prime.one_lt
  rw [Erdos142DomainProof.maran_all_primes prime hp] at threshold_at_n
  omega

#print axioms exists_coloring_iff
#print axioms avoiding_iff_below
end MixedPrimeColorings
