import CriterioNaEscalaLogaritmica

/-! The near-logarithmic comparison is pointwise. Smoothness is only
needed at the selected pairs of lengths. In particular, no iteration of
the smoothness hypothesis at neighbouring arguments is used. -/
namespace Erdos142NearScale
open Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142Counting Erdos142CountingTransfer
  Erdos142ContainerFamilies Erdos142DyadicGrid Erdos142RepeatedGrids
open scoped Topology
set_option maxHeartbeats 2000000

theorem dyadic_load_of_log {ι : Type*} {l : Filter ι} {N M : ι→ℕ}
    (infty : Tendsto N l atTop)
    (short : Tendsto (fun i => log (N i:ℝ)*(M i:ℝ)/(N i:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => (levelPlus (N i):ℝ)*(M i:ℝ)/(N i:ℝ)) l (𝓝 0) := by
  have lim := (tendsto_const_nhds (x:=(4:ℝ))).mul short
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall (fun i => by positivity)
  · filter_upwards [infty.eventually_ge_atTop 2] with i large
    have nn : 0<(N i:ℝ) := by exact_mod_cast (show 0<N i by omega)
    have lg := log_le_log (show 0<((2^(Nat.log 2 (N i)):ℕ):ℝ) by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N i≠0) :
        ((2^(Nat.log 2 (N i)):ℕ):ℝ) ≤ (N i:ℝ))
    push_cast at lg
    rw [log_pow] at lg
    have ln := log_le_log (by norm_num : 0<(2:ℝ)) (by exact_mod_cast large : (2:ℝ)≤N i)
    have cost := mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (N i)))
    have size : (levelPlus (N i):ℝ)≤4*log (N i:ℝ) := by
      dsimp [levelPlus]; push_cast; linarith only [lg,ln,cost,log_two_bounds.1]
    have bound := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (α:=ℝ) (M i))) nn.le
    exact bound.trans_eq (by ring)

theorem cover_along {ι : Type*} {l : Filter ι} {N M : ι→ℕ} {k : ℕ} (hk : 3≤k)
    (infty : Tendsto N l atTop) (pos : ∀ᶠ i in l, 0 < M i)
    (short : Tendsto (fun i => log (N i:ℝ)*(M i:ℝ)/(N i:ℝ)) l (𝓝 0))
    {η : ℝ} (ep : 0<η) (eu : η≤1/2) :
    ∀ᶠ i in l, Budget k (N i) (η*(r k (N i):ℝ)) ((1+4*η)*((N i:ℝ)*density k (M i))) := by
  obtain ⟨C,cp,comparison⟩ := finite_comparison hk ep eu
  have dec := dyadic_load_of_log infty short
  filter_upwards [pos,infty.eventually_ge_atTop 1,dec.eventually_lt_const (div_pos ep cp)] with i mp np fit
  have nn : 0<(N i:ℝ) := by exact_mod_cast np
  have h := (div_lt_div_iff₀ nn cp).mp fit
  exact comparison np mp (by nlinarith only [h])

theorem sharp_along {ι : Type*} {l : Filter ι} {N M : ι→ℕ} {k : ℕ} (hk : 3≤k)
    (infty : Tendsto N l atTop) (pos : ∀ᶠ i in l, 0 < M i)
    (short : Tendsto (fun i => log (N i:ℝ)*(M i:ℝ)/(N i:ℝ)) l (𝓝 0))
    (smooth : Tendsto (fun i => density k (M i)/density k (N i)) l (𝓝 1)) :
    Tendsto (fun i => ratio k (N i)) l (𝓝 1) := by
  have cmp {η : ℝ} (ep : 0<η) (eu : η≤1/2) :
      ∀ᶠ i in l, 1≤ratio k (N i) ∧ ratio k (N i)≤2*η+(1+4*η)*(density k (M i)/density k (N i)) := by
    filter_upwards [cover_along hk infty pos short ep eu,infty.eventually_ge_atTop 1] with i cov nn
    exact count_from_budget hk nn ep.le cov
  apply tendsto_order.mpr
  constructor
  · intro z hz
    exact (cmp (η:=1/2) (by norm_num) le_rfl).mono (fun _ h => hz.trans_le h.1)
  · intro z hz
    let η := min ((z-1)/16) (1/4)
    have ep : 0<η := lt_min (by linarith) (by norm_num)
    have eu : η≤1/2 := (min_le_right ..).trans (by norm_num)
    filter_upwards [cmp ep eu,smooth.eventually_lt_const (show (1:ℝ)<1+η by linarith)] with i h d
    have b := mul_lt_mul_of_pos_left d (by positivity : 0<1+4*η)
    have a : η≤(z-1)/16 := min_le_left ..
    have c : η≤1/4 := min_le_right ..
    nlinarith only [h.2,b,a,mul_nonneg ep.le (sub_nonneg.mpr c),hz]

#print axioms dyadic_load_of_log
#print axioms sharp_along
end Erdos142NearScale
