import ContinuaAteCobrar
import FimDaContinuacao

/-! Every clean block in the first half of the grid is affine or has a
forward interval whose surplus pays for its entire length. -/
namespace Erdos142Continuation
open Finset Erdos142Newton Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
set_option maxHeartbeats 2600000

theorem local_alternative {p N v T : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (big : 2^192 ≤ p) (fit : H⊆Icc 1 N) (heightN : N ≤ p^2)
    (hit : hits p N H) (run : SingletonRun p v T H col)
    (large : 2^40 ≤ T) (long : 66*bits p ≤ T)
    (tk : T ≤ (p-1)/2) (room : (v+(p-1)/2)*p ≤ N) :
    (∀ i,i < T → (col i:ℤ)=col 0+(i:ℤ)*((col 1:ℤ)-col 0)) ∨
      ∃ s,T < s ∧ s ≤ (p-1)/2 ∧ s ≤ 65*bits p*rowSurplus p v s H := by
  by_cases charged : ∃ s,T < s ∧ s ≤ (p-1)/2 ∧ s ≤ 65*bits p*rowSurplus p v s H
  · exact Or.inr charged
  left
  have pp : 0 < p := by omega
  have fits := (Nat.mul_le_mul_right p (Nat.add_le_add_left tk v)).trans room
  have logp := (Nat.le_log2 pp.ne').mpr big
  have lb (i : ℕ) (hi : i < T) : |(col i:ℤ)| ≤ (p:ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (run.columns i hi).2
  have all_ := eliminate_highest pp fits hit run
  intro i hi
  apply affine_of_vanishing (L:=T) _ hi
  apply all_
  intro m two mt deg non top_
  by_cases quadratic : m=2
  · subst m
    have dv := prime_product_dvd pp fits hit run two top_
    have up := (Nat.le_of_dvd (Int.natAbs_pos.mpr non) dv).trans (coefficient_size (fun i hi => lb i (by omega)))
    have lp : 0 < bits p := Nat.zero_lt_succ _
    exact (quadratic_test pp large (by omega)).not_ge up
  let A:=physicalCoeff p v (coeff (fun i => (col i:ℤ)))
  have start_ := initialize_prefix pp fits hit run (by omega : 1 ≤ m) mt top_
  have slim : m+2+2*bits p ≤ 16*bits p := by dsimp only [degreeLimit,bits] at *;omega
  have step := extend_or_charge pp fit heightN room hit tk large long (by omega : 1 ≤ m) slim start_
  rcases step with full|stop_
  · have nz : A m≠0 := by simpa [A,physicalCoeff,show m≠0 by omega,show m≠1 by omega] using non
    exact cannot_reach_half big (by omega) deg nz fit heightN full
  · exact charged stop_

#print axioms local_alternative
end Erdos142Continuation
