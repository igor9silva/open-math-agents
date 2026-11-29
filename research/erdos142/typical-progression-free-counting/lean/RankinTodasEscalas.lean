import DensidadeRankin

/-! An explicit all-length cubic-root lower bound. A longer interval has
density at most twice the density of a shorter one; this fills the gaps
between the dyadic construction scales without paying the length ratio. -/
namespace Erdos142Rankin
open Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142ScaleBlocks Erdos142MovingBudget Erdos142MovingWindows
set_option maxHeartbeats 2200000

theorem all_lengths {k n : ℕ} (hk : 5 ≤ k) (hn : 2 ≤ n) :
    -log (density k n) ≤ 48*(log (n:ℝ))^(1/3:ℝ) := by
  have n₀ : 0 < n := by omega
  have realn : 0 < (n:ℝ) := by exact_mod_cast n₀
  have lpos : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have log2low : (1:ℝ)/2 ≤ log 2 := by
    have tmp := one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ)); norm_num at tmp ⊢; linarith
  have log2hi : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  let z := (log (n:ℝ))^(1/3:ℝ)
  have zp : 0 < z := rpow_pos_of_pos lpos _
  have cube : z^3=log (n:ℝ) := by
    simpa only [z,one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n:=3) lpos.le (by decide)
  have floorZ : (1:ℝ)/2 ≤ z := by
    by_contra! low
    have power := pow_lt_pow_left₀ low zp.le (by decide : (3:ℕ) ≠ 0)
    have base := log_le_log (by norm_num : 0 < (2:ℝ)) (by exact_mod_cast hn : (2:ℝ) ≤ n)
    nlinarith only [power,cube,log2low,base]
  let u := ⌈z⌉₊
  have upper : z ≤ (u:ℝ) := Nat.le_ceil z
  have rounding : (u:ℝ) < z+1 := Nat.ceil_lt_add_one zp.le
  have u₀ : 0 < u := by exact_mod_cast zp.trans_le upper
  have upCube := pow_le_pow_left₀ zp.le upper 3
  rw [cube] at upCube
  have logScale : log (n:ℝ) ≤ ((2*u^3:ℕ):ℝ)*log 2 := by
    push_cast
    nlinarith only [upCube,mul_le_mul_of_nonneg_right log2low (by positivity : 0 ≤ (u:ℝ)^3)]
  have room : n ≤ 2^(2*u^3) := by
    have test := exp_le_exp.mpr logScale
    rw [←log_pow,exp_log realn,exp_log (by positivity)] at test
    exact_mod_cast test
  have big := dyadic_rankin hk u u₀
  unfold budget Erdos142ScaleBlocks.D at big
  have m₀ : 0 < 2^(2*u^3) := by positivity
  have cmp := compare_density (k:=k) (by omega) n₀ m₀ (show 0 < 1 by decide) (by simpa using room : 1*n ≤ 2^(2*u^3))
  have dbl : density k (2^(2*u^3)) ≤ 2*density k n := by norm_num at cmp; exact cmp
  have pn := (exp_pos _).trans_le (behrend_density (by omega : 3 ≤ k) n n₀)
  have pm := (exp_pos _).trans_le (behrend_density (by omega : 3 ≤ k) _ m₀)
  have ln := log_le_log pm dbl
  rw [log_mul (by norm_num) pn.ne'] at ln
  change -log (density k n) ≤ 48*z
  linarith only [ln,big,rounding,log2hi,floorZ]

theorem explicit_rankin {k n : ℕ} (hk : 5 ≤ k) (hn : 2 ≤ n) :
    (n:ℝ)*exp (-48*(log (n:ℝ))^(1/3:ℝ)) ≤ r k n := by
  have h := all_lengths hk hn
  have pos := (exp_pos _).trans_le (behrend_density (by omega : 3 ≤ k) n (by omega))
  have bound := exp_le_exp.mpr (show -48*(log (n:ℝ))^(1/3:ℝ) ≤ log (density k n) by linarith only [h])
  rw [exp_log pos] at bound
  rw [mul_comm]
  exact (le_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))).mp bound

#print axioms explicit_rankin
end Erdos142Rankin
