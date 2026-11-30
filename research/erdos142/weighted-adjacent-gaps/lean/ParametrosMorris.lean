import TransferenciaDeContagem

/-! Quantitative hypotheses for using Morris--Ortega--Rué Proposition 4.1
at the actual rounded length. All estimates here are unconditional. -/
namespace Erdos142CountingParameters
open Filter Real Erdos142MorrisThreshold Erdos142FingerprintEntropy Erdos142CountingTransfer
open scoped Topology
set_option maxHeartbeats 1800000

private noncomputable def y (n : ℕ) : ℝ := sqrt (log (n:ℝ))
private theorem y_lim : Tendsto y atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

private theorem y_sq {n : ℕ} (hn : 1 ≤ n) : (y n)^2=log (n:ℝ) :=
  sq_sqrt (log_nonneg (by exact_mod_cast hn))

private theorem inner_bound {n : ℕ} (hn : 0 < n) :
    (inner n:ℝ)/n ≤ exp (-(y n)) := by
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (div_le_iff₀ nn).mpr
  rw [mul_comm]
  exact Nat.floor_le (mul_nonneg nn.le (exp_pos _).le)

theorem inner_small : Tendsto (fun n : ℕ => (inner n:ℝ)/n) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity))
    ((eventually_ge_atTop 1).mono (fun n h => inner_bound (by omega : 0 < n)))
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp y_lim)

theorem probability_small {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (probability k) atTop (𝓝 0) := by
  have kk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have scaled := Filter.Tendsto.atTop_div_const (f:=y) (by positivity : 0 < 4*(k:ℝ)) y_lim
  change Tendsto (fun n : ℕ => exp (-y n/(4*(k:ℝ)))) atTop (𝓝 0)
  simpa only [Function.comp_def,neg_div] using
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp scaled)

private theorem inner_large : ∀ᶠ n : ℕ in atTop, exp (y n) ≤ inner n := by
  filter_upwards [y_lim.eventually_ge_atTop 3,eventually_ge_atTop 1] with n large hn
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have size : 2*y n ≤ log (n:ℝ)-y n := by
    rw [←y_sq hn]; nlinarith only [mul_nonneg (by linarith : 0 ≤ y n) (show 0 ≤ y n-3 by linarith)]
  have e : 2 ≤ exp (y n) := by linarith only [add_one_le_exp (y n),large]
  have ex : exp (y n)+1 ≤ exp (2*y n) := by
    rw [two_mul,exp_add]
    nlinarith only [e,sq_nonneg (exp (y n)-2)]
  have before := ex.trans (exp_le_exp.mpr size)
  rw [exp_sub,exp_log nn,div_eq_mul_inv,←exp_neg] at before
  have floor := Nat.lt_floor_add_one ((n:ℝ)*exp (-(y n)))
  change (n:ℝ)*exp (-(y n)) < (inner n:ℝ)+1 at floor
  linarith only [before,floor]

theorem inner_times_delta : Tendsto (fun n : ℕ => (inner n:ℝ)*delta n) atTop atTop := by
  have ll := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have h := (tendsto_exp_div_rpow_atTop 2).comp y_lim
  apply tendsto_atTop_mono' atTop ?_ h
  filter_upwards [ll.eventually_ge_atTop 1,inner_large,y_lim.eventually_ge_atTop 1,eventually_ge_atTop 2]
    with n big lower yp hn
  change 1 ≤ log (log (n:ℝ)) at big
  have lpos : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have yl := y_sq (by omega : 1 ≤ n)
  have small := log_le_sub_one_of_pos lpos
  have den : log (log (n:ℝ)) ≤ (y n)^2 := by linarith only [small,yl]
  have llp : 0 < log (log (n:ℝ)) := by linarith only [big]
  change exp (y n)/(y n)^(2:ℝ) ≤ (inner n:ℝ)*delta n
  rw [rpow_two]
  calc
    _ ≤ (inner n:ℝ)/log (log (n:ℝ)) := div_le_div₀ (by positivity) lower llp den
    _ ≤ _ := by
      unfold delta
      have nonneg : 0 ≤ (inner n:ℝ)/log (log (n:ℝ)) := div_nonneg (by positivity) llp.le
      linarith only [show (inner n:ℝ)*(8/log (log (n:ℝ)))=8*((inner n:ℝ)/log (log (n:ℝ))) by ring,nonneg]

theorem cheap_cover_scale {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => log (n:ℝ)*(1/delta n)^2*((inner n:ℝ)/n)^(1/(2*(k:ℝ))) /
      probability k n) atTop (𝓝 0) := by
  let b := 1/(4*(k:ℝ))
  have kk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have bp : 0 < b := by dsimp [b]; positivity
  have ll := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have target : Tendsto (fun n : ℕ => (y n)^6*exp (-b*y n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_ofNat] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 b bp).comp y_lim
  apply squeeze_zero' ?_ ?_ target
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have nn : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have p : 0 < probability k n := exp_pos _
    positivity
  · filter_upwards [ll.eventually_ge_atTop 1,eventually_ge_atTop 2] with n big hn
    change 1 ≤ log (log (n:ℝ)) at big
    have nn := y_sq (by omega : 1 ≤ n)
    have llp : 0 < log (log (n:ℝ)) := by linarith only [big]
    have logp := log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < n)
    have inv : 1/delta n=log (log (n:ℝ))/8 := by unfold delta; field_simp
    have sm : 1/delta n ≤ (y n)^2 := by
      rw [inv]; linarith only [log_le_sub_one_of_pos logp,nn,big]
    have vpos : 0 ≤ 1/delta n := by rw [inv]; positivity
    have polynomial : log (n:ℝ)*(1/delta n)^2 ≤ (y n)^6 := by
      rw [←nn]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vpos sm 2) (sq_nonneg _)).trans_eq (by ring)
    have radial := rpow_le_rpow (by positivity : 0 ≤ (inner n:ℝ)/n)
      (inner_bound (by omega : 0 < n)) (by positivity : 0 ≤ 1/(2*(k:ℝ)))
    have free : ((inner n:ℝ)/n)^(1/(2*(k:ℝ))) ≤ exp (-b*y n)*probability k n := by
      apply radial.trans_eq
      rw [←exp_mul,show probability k n=exp (-y n/(4*(k:ℝ))) by rfl,←exp_add]
      congr 1
      dsimp [b]; field_simp; ring
    have pp : 0 < probability k n := exp_pos _
    apply (div_le_iff₀ pp).mpr
    calc
      _ ≤ (y n)^6*(exp (-b*y n)*probability k n) := mul_le_mul polynomial free (by positivity) (by positivity)
      _ = _ := by ring

#print axioms inner_small
#print axioms inner_times_delta
#print axioms probability_small
#print axioms cheap_cover_scale
end Erdos142CountingParameters
