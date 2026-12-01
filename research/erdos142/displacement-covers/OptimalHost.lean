import SingerDifferenceSet
import SparseConsequences
import Mathlib.NumberTheory.Bertrand

/-! A four-progression-free host realizing every displacement through Q with
steps 1, 3 or 4, with unconditional square-root size and linear diameter. -/
namespace ParallelTriples.Singer
open Finset ParallelTriples.Patterns ParallelTriples.Comparison

theorem optimal_host (Q : ℕ) :
    ∃ B : Finset ℕ, Free B ∧ B.card ≤ 192 * (2 * (Q/31+1).sqrt + 1) ∧
      (∀ j ∈ B, j ≤ 35154*(Q/31+1)+2470) ∧
      ∀ d ≤ Q, ∃ s ∈ ({1,3,4} : Finset ℕ), ∃ x, row B s x ∧ row B s (x+d) := by
  let m := Q/31+1
  have pos : 0 < m.sqrt := Nat.sqrt_pos.mpr (by dsimp [m]; omega)
  obtain ⟨p, prime, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul m.sqrt pos.ne'
  have : Fact (Nat.Prime p) := ⟨prime⟩
  have : NeZero (p^2+p+1) := ⟨by omega⟩
  obtain ⟨P, size, perf⟩ := prime_perfect_set p
  have present : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨B, safe, small, width, covers⟩ := from_perfect present perf
  have low : m < p^2 := (Nat.lt_succ_sqrt' m).trans_le (Nat.pow_le_pow_left lo 2)
  have high : p^2 ≤ 4*m := calc
    p^2 ≤ (2*m.sqrt)^2 := Nat.pow_le_pow_left hi 2
    _ = 4*(m.sqrt*m.sqrt) := by ring
    _ ≤ 4*m := Nat.mul_le_mul_left 4 (Nat.sqrt_le m)
  have sizep : p ≤ 2*m := hi.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le_self m))
  refine ⟨B, safe, ?_, ?_, ?_⟩
  · rw [size] at small
    change B.card ≤ 192 * (2*m.sqrt+1)
    omega
  · intro j hj
    have bound := width j hj
    change j ≤ 35154*m+2470
    have hm : 0 < m := by dsimp [m]; omega
    omega
  · intro d hd
    apply covers
    dsimp [m] at low
    omega

#print axioms optimal_host
end ParallelTriples.Singer
