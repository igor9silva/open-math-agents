import RankinTodasEscalas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! At the Morris--Ortega--Rué container probability the logarithm of the
number of fingerprints is negligible relative to the actual extremal size. -/
namespace Erdos142FingerprintEntropy
open Real Filter Erdos142Seven Erdos142Rankin
open scoped Topology
set_option maxHeartbeats 1700000

noncomputable def probability (k n : ℕ) : ℝ := exp (-sqrt (log (n:ℝ))/(4*(k:ℝ)))
private noncomputable def root (n : ℕ) : ℝ := (log (n:ℝ))^(1/6:ℝ)

private theorem root_atTop : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

private theorem powers {n : ℕ} (hn : 1 ≤ n) :
    (root n)^6=log (n:ℝ) ∧ (root n)^3=sqrt (log (n:ℝ)) ∧
    (root n)^2=(log (n:ℝ))^(1/3:ℝ) := by
  have nonneg := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have x₀ : 0 ≤ root n := rpow_nonneg nonneg _
  have six : (root n)^6=log (n:ℝ) := by
    simpa only [root,one_div,Nat.cast_ofNat] using rpow_inv_natCast_pow (n:=6) nonneg (by decide)
  refine ⟨six,?_,?_⟩
  · rw [←six,show (root n)^6=((root n)^3)^2 by ring,sqrt_sq (by positivity)]
  · rw [←six,show (root n)^6=((root n)^2)^3 by ring]
    simpa only [one_div,Nat.cast_ofNat] using
      (pow_rpow_inv_natCast (x:=(root n)^2) (n:=3) (by positivity) (by decide)).symm

theorem expected_nontrivial {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ probability k n*(n:ℝ) := by
  have llim := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [llim.eventually_ge_atTop 1,eventually_ge_atTop 1] with n ln hn
  change 1 ≤ log (n:ℝ) at ln
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have kk : (1:ℝ) ≤ k := by exact_mod_cast hk
  have s := sq_sqrt (by linarith : 0 ≤ log (n:ℝ))
  have t := sqrt_le_sqrt ln
  rw [sqrt_one] at t
  have rootLe : sqrt (log (n:ℝ)) ≤ log (n:ℝ) := by nlinarith only [s,t]
  have divle : sqrt (log (n:ℝ))/(4*(k:ℝ)) ≤ log (n:ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [rootLe,mul_nonneg (show 0 ≤ log (n:ℝ) by linarith) (show 0 ≤ 4*(k:ℝ)-1 by linarith)]
  change 1 ≤ exp _*(n:ℝ)
  conv_rhs => rhs; rw [←exp_log nn]
  rw [←exp_add,one_le_exp_iff]
  rw [neg_div]
  linarith only [divle]

theorem entropy_zero {k : ℕ} (hk : 5 ≤ k) :
    Tendsto (fun n : ℕ => probability k n*(n:ℝ)*log ((n:ℝ)+1)/(r k n:ℝ)) atTop (𝓝 0) := by
  let b := 1/(8*(k:ℝ))
  have kk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have bp : 0 < b := by dsimp [b]; positivity
  have twice : 1/(4*(k:ℝ))=2*b := by dsimp [b]; field_simp; ring
  have limiting : Tendsto (fun n : ℕ => 2*((root n)^6*exp (-b*root n))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 b bp).comp root_atTop
    simpa only [Function.comp_apply,rpow_ofNat,mul_zero] using (tendsto_const_nhds (x:=2)).mul h
  apply squeeze_zero' ?_ ?_ limiting
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (by positivity))
      (log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ (n:ℝ)+1))) (by positivity)
  · filter_upwards [eventually_ge_atTop 2,root_atTop.eventually_ge_atTop (max 1 (48/b))] with n hn big
    let x := root n
    have xp : 1 ≤ x := (le_max_left _ _).trans big
    have price : 48 ≤ b*x := by
      simpa only [mul_comm] using (div_le_iff₀ bp).mp ((le_max_right _ _).trans big)
    obtain ⟨six,three,two⟩ := powers (by omega : 1 ≤ n)
    change x^6=_ at six
    change x^3=_ at three
    change x^2=_ at two
    have base := explicit_rankin hk hn
    rw [←two,neg_mul,exp_neg] at base
    have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have rr : 0 < (r k n : ℝ) := (mul_pos nn (inv_pos.mpr (exp_pos _))).trans_le base
    have ratio : (n:ℝ)/(r k n:ℝ) ≤ exp (48*x^2) := by
      apply (div_le_iff₀ rr).mpr
      rw [←div_eq_mul_inv] at base
      simpa only [mul_comm] using (div_le_iff₀ (exp_pos _)).mp base
    have sup : probability k n*exp (48*x^2) ≤ exp (-b*x) := by
      unfold probability
      rw [←three,←exp_add,exp_le_exp]
      have x₃ : x ≤ x^3 := by nlinarith only [mul_nonneg (sub_nonneg.mpr xp) (by positivity : 0 ≤ x^2+x)]
      have cost := mul_le_mul_of_nonneg_right price (sq_nonneg x)
      rw [div_eq_mul_inv,←one_div,twice]
      nlinarith only [cost,mul_le_mul_of_nonneg_left x₃ bp.le]
    have logbound : log ((n:ℝ)+1) ≤ 2*x^6 := by
      have nn₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
      have room : (n:ℝ)+1 ≤ (n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-2)]
      have h := log_le_log (by positivity : 0 < (n:ℝ)+1) room
      simpa only [log_pow,Nat.cast_ofNat,six] using h
    have gn : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by linarith only [nn])
    have prob₀ : 0 ≤ probability k n := (exp_pos _).le
    calc
      _ = (probability k n*((n:ℝ)/(r k n:ℝ)))*log ((n:ℝ)+1) := by ring
      _ ≤ exp (-b*x)*(2*x^6) := mul_le_mul ((mul_le_mul_of_nonneg_left ratio prob₀).trans sup)
        logbound gn (exp_pos _).le
      _ = _ := by change _ = 2*(x^6*exp (-b*x)); ring

#print axioms expected_nontrivial
#print axioms entropy_zero
end Erdos142FingerprintEntropy
