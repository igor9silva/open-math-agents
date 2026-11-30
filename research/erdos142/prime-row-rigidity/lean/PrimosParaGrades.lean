import ParametrosMorris
import Mathlib.NumberTheory.Chebyshev

/-! Enough prime steps for the boundary-free sampling estimate at the
Morris--Ortega--Rué scale. Constants are chosen for elementary comparisons. -/
namespace Erdos142GridPrimes
open Filter Real Erdos142MorrisThreshold Erdos142FingerprintEntropy Erdos142CountingTransfer
open scoped Topology Nat.Prime
set_option maxHeartbeats 2200000

noncomputable def radius (n : ℕ) : ℝ := sqrt (log (n:ℝ))
noncomputable def cutoff (n : ℕ) : ℕ := ⌊exp (radius n/2)⌋₊
noncomputable def primes (n : ℕ) := (cutoff n).primesLE

theorem radius_atTop : Tendsto radius atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

private theorem log_two_lower : (1:ℝ)/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
  norm_num at h ⊢; linarith

theorem many (n : ℕ) (large : 64 ≤ radius n) :
    exp (radius n/2)/(4*radius n) ≤ ((primes n).card:ℝ) := by
  let y := radius n
  let x := exp (y/2)
  have yp : 0 < y := by dsimp [y]; linarith only [large]
  have xp : 1 < x := one_lt_exp_iff.mpr (by positivity)
  have x₀ : 0 < x := (by positivity : (0:ℝ) < 1).trans xp
  have lx : log x=y/2 := log_exp _
  have lots : 2*y+12 ≤ x := by
    have a := add_one_le_exp (y/4)
    have a₀ : 0 ≤ y/4+1 := by positivity
    have sq := pow_le_pow_left₀ a₀ a 2
    have id : (exp (y/4))^2=x := by
      rw [pow_two,←exp_add]
      dsimp [x]; congr 1; ring
    rw [id] at sq
    change 64 ≤ y at large
    nlinarith only [sq,large,mul_nonneg (show 0 ≤ y-64 by linarith) (show 0 ≤ y by linarith)]
  have logSmall : log (x+2) ≤ y/2+1 := by
    have h := log_le_log (by positivity : 0 < x+2) (by linarith only [lots,yp] : x+2 ≤ 2*x)
    rw [log_mul (by norm_num) x₀.ne',lx] at h
    linarith only [h,log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have numerator : x/4 ≤ (x-1)*log 2-log (x+2) := by
    have mult := mul_le_mul_of_nonneg_left log_two_lower (sub_nonneg.mpr xp.le)
    nlinarith only [mult,lots,logSmall]
  have cheb := Chebyshev.pi_ge' xp
  rw [lx] at cheb
  change x/(4*y) ≤ (((Nat.primesLE ⌊x⌋₊).card:ℕ):ℝ)
  rw [Nat.primesLE_card_eq_primeCounting]
  apply le_trans _ cheb
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right numerator yp.le,mul_nonneg x₀.le yp.le]

theorem step_count_error {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (large : 64 ≤ radius n) :
    (Nat.log 2 n:ℝ)/(((primes n).card:ℝ)*(probability k n)^(k-1)) ≤
      8*(radius n)^3*exp (-(radius n)/4) := by
  let y := radius n
  let q := probability k n
  have yp : 0 < y := by dsimp [y]; linarith only [large]
  have kk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have sq : y^2=log (n:ℝ) := sq_sqrt (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  have lg : (Nat.log 2 n:ℝ) ≤ 2*y^2 := by
    have h := log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 n)) (by
      exact_mod_cast Nat.pow_log_le_self 2 (show n≠0 by omega) : (2:ℝ)^(Nat.log 2 n) ≤ n)
    rw [log_pow,←sq] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left log_two_lower (by positivity : 0 ≤ (Nat.log 2 n:ℝ))]
  have q₀ : 0 < q := exp_pos _
  have q₁ : q ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by change -y ≤ 0; linarith) (by positivity))
  have qk : q^k=exp (-y/4) := by
    change exp (-y/(4*(k:ℝ))) ^ k=_
    rw [←exp_nat_mul]
    congr 1; field_simp <;> ring
  have price : exp (-y/4) ≤ q^(k-1) := qk ▸ pow_le_pow_of_le_one q₀.le q₁ (Nat.sub_le k 1)
  have paid : exp (y/4)/(4*y) ≤ ((primes n).card:ℝ)*q^(k-1) := by
    have h := mul_le_mul (many n large) price (exp_pos _).le (by positivity)
    apply le_trans _ h
    change exp (y/4)/(4*y) ≤ exp (y/2)/(4*y)*exp (-y/4)
    apply le_of_eq
    rw [div_mul_eq_mul_div,←exp_add]
    congr 2; ring
  have denom := (div_pos (exp_pos _) (by positivity : 0 < 4*y)).trans_le paid
  apply (div_le_iff₀ denom).mpr
  have factor : 0 ≤ 8*y^3*exp (-y/4) := by positivity
  have mul := mul_le_mul_of_nonneg_left paid factor
  apply lg.trans (le_trans _ mul)
  apply le_of_eq
  have inv : exp (-y/4)=(exp (y/4))⁻¹ := by rw [neg_div,exp_neg]
  rw [inv]; field_simp; ring

theorem padded_error {n : ℕ} (hn : 0 < n) :
    (cutoff n:ℝ)*(inner n:ℝ)/(n:ℝ) ≤ exp (-(radius n)/2) := by
  let y := radius n
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have d : (cutoff n:ℝ) ≤ exp (y/2) := Nat.floor_le (exp_pos _).le
  have m : (inner n:ℝ) ≤ (n:ℝ)*exp (-y) := Nat.floor_le (mul_nonneg nn.le (exp_pos _).le)
  apply (div_le_iff₀ nn).mpr
  calc
    _ ≤ exp (y/2)*((n:ℝ)*exp (-y)) := mul_le_mul d m (by positivity) (exp_pos _).le
    _ = exp (-y/2)*(n:ℝ) := by
      rw [mul_left_comm,←exp_add]
      rw [show y/2+-y= -y/2 by ring,mul_comm]

#print axioms many
#print axioms step_count_error
#print axioms padded_error
end Erdos142GridPrimes
