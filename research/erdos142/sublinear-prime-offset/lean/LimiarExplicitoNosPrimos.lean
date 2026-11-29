import DesvioSublinearNosPrimos

/-! An effective double-exponential sufficient prime threshold for each
inverse-linear-scale tolerance. The constants are chosen for simplicity. -/
namespace Erdos142EffectivePrimeOffset
open Finset Real Erdos142FactorialSieve Erdos142GroupedSteps Erdos142SublinearPrimeOffset
open Erdos142PrimePlateau Erdos142FirstHorizon
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096

def sieveLength (R : ℕ) := 2^(256*R)
def groupMod (R : ℕ) := (64*R*sieveLength R).factorial

private theorem totient_saving (R : ℕ) : 64*R*(sieveLength R).factorial.totient ≤ (sieveLength R).factorial := by
  let M := sieveLength R
  let F := M.factorial
  have mp : 0 < (M:ℝ) := by dsimp [M,sieveLength]; positivity
  have le := log_le_log mp (show (M:ℝ) ≤ M+1 by linarith)
  have hcost : log ((M:ℝ)+1) ≤ harmonicSum M := by
    simpa [harmonicSum,harmonic_eq_sum_Icc,one_div] using log_add_one_le_harmonic M
  have lv : log (M:ℝ) = (256*(R:ℝ))*log 2 := by simp [M,sieveLength,log_pow]
  have lt : (1/2:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  have weight := mul_le_mul_of_nonneg_left lt (show 0 ≤ 256*(R:ℝ) by positivity)
  have bound : 128*(R:ℝ) ≤ harmonicSum M := by linarith only [weight,lv,le,hcost]
  have mul := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg F.totient)
  have sieve := harmonic_sieve M
  change (F.totient:ℝ)*harmonicSum M ≤ 2*F at sieve
  have out : (64:ℝ)*R*F.totient ≤ F := by nlinarith only [mul,sieve]
  exact_mod_cast out

theorem factorial_threshold {p R : ℕ} (prime : p.Prime) (rpos : 4 ≤ R)
    (large : 16*R*(3+(4*R*(8*groupMod R)^2)*groupMod R) ≤ p) :
    firstFailure p ≤ start p+p/R := by
  let M := sieveLength R
  let F := M.factorial
  let Q := groupMod R
  have qp : 0 < Q := Nat.factorial_pos _
  have fp : 0 < F := Nat.factorial_pos _
  change 16*R*(3+(4*R*(8*Q)^2)*Q) ≤ p at large
  have enough : 4*Q+1 ≤ p := by
    have k : 4 ≤ 4*R*(8*Q)^2 := by nlinarith [Nat.one_le_pow 2 (8*Q) (by omega)]
    have four := Nat.mul_le_mul_right Q k
    have scale := Nat.le_mul_of_pos_left (3+(4*R*(8*Q)^2)*Q) (show 0 < 16*R by omega)
    omega
  have incl : F ≤ Q := by
    apply Nat.factorial_le
    change M ≤ 64*R*M
    apply Nat.le_mul_of_pos_left
    omega
  have fee : 32*R*(1+F) ≤ p := by
    have powpos : 1 ≤ (8*Q)^2 := Nat.one_le_pow 2 (8*Q) (by omega)
    have big : 4 ≤ 4*R*(8*Q)^2 := by nlinarith [Nat.mul_le_mul_left (4*R) powpos]
    have push := Nat.mul_le_mul_right Q big
    have line : 2*(1+F) ≤ 3+(4*R*(8*Q)^2)*Q := by omega
    calc
      _ = (16*R)*(2*(1+F)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ line).trans large
  apply from_counts prime rpos qp enough large
  have count := compressed (p:=p) (L:=64*R) (M:=M) (by omega)
  change (groups p Q).card ≤ p/(64*R)+1+F.totient*(p/F+1) at count
  have sie := totient_saving R
  change 64*R*F.totient ≤ F at sie
  have part1 := Nat.div_mul_le_self p (64*R)
  have prod := Nat.mul_le_mul_right (p/F) sie
  have part2 := Nat.div_mul_le_self p F
  have phi : F.totient ≤ F := Nat.totient_le _
  have add := Nat.mul_le_mul_left (16*R) count
  have phi_fee := Nat.mul_le_mul_left (32*R) (Nat.succ_le_succ phi)
  nlinarith only [part1,prod,part2,fee,add,phi_fee]

#print axioms factorial_threshold
end Erdos142EffectivePrimeOffset
