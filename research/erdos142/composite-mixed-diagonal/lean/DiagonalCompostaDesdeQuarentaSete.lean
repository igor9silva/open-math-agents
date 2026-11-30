import ExtensaoDaDiagonalComposta
import ColoracaoDaDiagonalComposta
import PlatoComUmParIgual

/-! Maran, Reddy, Sharma and Tripathi, Conjecture 4.1 for primes at
least 47. The forbidden-step certificates are shared with the work
on Conjecture 4.2. -/
namespace Erdos142Composite
open Finset Erdos142PrimeRigidity Erdos142MixedPlateau Erdos142MissingSites Erdos142Diagonal
set_option maxHeartbeats 2600000

theorem forbidden_steps {p : ℕ} (prime : p.Prime) (low : 41 ≤ p) :
    ¬StepCover p ((p-1)/3) 3 := by
  by_cases first_ : p ≤ 53
  · exact no_small_cover (by omega) first_
  by_cases second_ : p ≤ 67
  · exact no_middle_cover (by omega) second_
  have last_ : 71 ≤ p := by by_contra! bad;interval_cases p <;> norm_num1 at prime
  by_cases moderate : p < 256
  · exact no_medium_cover prime last_ moderate
  intro cover
  have fee:=step_cover_bits prime.pos (show (p-1)/3<p by omega) cover
  have high : 8 ≤ p.log2 := (Nat.le_log2 prime.ne_zero).mpr (by omega)
  have grow (n : ℕ) (hn : 8 ≤ n) : 21*(n+1)+12 < 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ];omega
  have max_ := (grow _ high).trans_le (Nat.log2_self_le prime.ne_zero)
  unfold bits at fee;omega

theorem composite_from_47 {p : ℕ} (prime : p.Prime) (low : 47 ≤ p) (comp : ¬(p+2).Prime) :
    w₂ (p+2) (p+2)=p*(p+1)+3 := by
  apply le_antisymm _ (composite_diagonal_lower prime (by omega))
  let A:=(p-1)/3
  let s:=(A-1)/2
  have block : 3*A ≤ p-1 := Nat.mul_div_le ..
  have lower : 15 ≤ A := by dsimp [A];omega
  have sl : 7 ≤ s := by dsimp [s];omega
  have long : 2*s+1 ≤ A := by dsimp only [s];omega
  have near : p ≤ 6*s+9 := by dsimp only [s,A];omega
  have sq : p+2 ≤ s*(s+1) := by
    have growth:=Nat.mul_le_mul_right s sl
    nlinarith only [growth,sl,near]
  have spread : p+2 ≤ 4*(A-1) := by dsimp only [A];omega
  apply mixed_le_of_no_hit (by omega) (by have h:=Nat.le_mul_of_pos_right p (show 0 < p+1 by omega);omega)
  intro H fit hit budget
  have cap : H.card ≤ p+1 := by omega
  have seed:=initial_chain prime (by omega) comp block (by omega) sq long spread hit cap
  exact no_diagonal_chain prime (by omega) rfl (by omega) (by omega) fit hit cap seed (forbidden_steps prime (by omega))

#print axioms composite_from_47
end Erdos142Composite
