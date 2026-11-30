import BlocosUniformes

/-! Almost every multiplicative block has nearly constant density at all its
integer lengths. The exceptional set is measured among block exponents. -/
namespace Erdos142ScaleBlocks
open Finset Real Filter Erdos142ScaleLoss
open scoped Topology
set_option maxHeartbeats 1600000

private theorem choose_padding {b : ℕ} (hb : 1 < b) {c : ℝ} (hc : 0 < c) (small : c < 1) :
    ∃ L : ℕ, ∃ s : ℝ, 0 < s ∧ (1+1/(b:ℝ)^L)^2*c ≤ exp (-s) := by
  have base : 1 < (b:ℝ) := by exact_mod_cast hb
  have zero : Tendsto (fun L : ℕ => 1/(b:ℝ)^L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt base)
  have lim : Tendsto (fun L : ℕ => (1+1/(b:ℝ)^L)^2*c) atTop (𝓝 c) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).add zero).pow 2).mul (tendsto_const_nhds (x:=c))
  obtain ⟨L,close⟩ := (lim.eventually_lt_const small).exists
  let x := (1+1/(b:ℝ)^L)^2*c
  have pos : 0 < x := by dsimp [x]; positivity
  refine ⟨L,-log x,neg_pos.mpr (log_neg pos close),?_⟩
  rw [neg_neg,exp_log pos]

theorem blocks_zero_density {k b H : ℕ} {c : ℝ} (hk : 3 ≤ k) (hb : 1 < b)
    (hc : 0 < c) (small : c < 1) :
    Tendsto (fun J : ℕ => ((blocks k b H c J).card : ℝ)/J) atTop (𝓝 0) := by
  obtain ⟨L,s,hs,margin⟩ := choose_padding hb hc small
  let w := L+L+H
  let C := (w:ℝ)*4*sqrt (2*log (b:ℝ))/s
  have lb : 0 ≤ log (b:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  have estimate (J : ℕ) (late : max 1 w ≤ J) :
      ((blocks k b H c J).card:ℝ)/J ≤ (L:ℝ)/J+C/sqrt (J:ℝ) := by
    have pos : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
    have before : (w:ℝ) ≤ J := by exact_mod_cast (show w ≤ J by omega)
    have rad : ((J+w:ℕ):ℝ)*log (b:ℝ) ≤ (J:ℝ)*(2*log (b:ℝ)) := by
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right before lb]
    have root := sqrt_le_sqrt rad
    rw [sqrt_mul pos.le] at root
    have count := block_count (L:=L) (H:=H) hk (by omega) hc.le hs.le margin J
    change s*((blocks k b H c J).card:ℝ) ≤ s*L+(w:ℝ)*(4*sqrt (((J+w:ℕ):ℝ)*log (b:ℝ))) at count
    have hC : s*C=(w:ℝ)*4*sqrt (2*log (b:ℝ)) := by dsimp [C]; field_simp
    have hcard : ((blocks k b H c J).card:ℝ) ≤ L+C*sqrt (J:ℝ) := by
      apply (mul_le_mul_iff_right₀ hs).mp
      have scale := mul_le_mul_of_nonneg_left root (show 0 ≤ (w:ℝ)*4 by positivity)
      nlinarith only [count,scale,congrArg (·*sqrt (J:ℝ)) hC]
    calc
      _ ≤ ((L:ℝ)+C*sqrt (J:ℝ))/J := div_le_div_of_nonneg_right hcard pos.le
      _ = _ := by
        rw [add_div]
        congr 1
        exact (div_eq_div_iff pos.ne' (sqrt_pos.mpr pos).ne').mpr (by rw [mul_assoc,←sq,sq_sqrt pos.le])
  apply squeeze_zero' (Eventually.of_forall (fun J => by positivity)) ((eventually_ge_atTop (max 1 w)).mono estimate)
  have first : Tendsto (fun J : ℕ => (L:ℝ)/J) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have second : Tendsto (fun J : ℕ => C/sqrt (J:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using first.add second

#print axioms blocks_zero_density
end Erdos142ScaleBlocks
