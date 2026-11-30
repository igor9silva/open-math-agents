import EscalasBehrend

/-! At a fixed integer dilation b, the proportion of geometric scales with
growth at most any fixed c<b tends to zero, with an explicit finite bound. -/
namespace Erdos142GeometricScales
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss
open scoped Topology
set_option maxHeartbeats 1400000

noncomputable def exceptional (k b : ℕ) (c : ℝ) (J : ℕ) : Finset ℕ :=
  (range J).filter (fun j => (r k (b^(j+1)) : ℝ)≤c*(r k (b^j) : ℝ))

private theorem cancel_scale {p q : ℝ} (hp : 0<p) (hq : 0<q) (v u c : ℝ) :
    v/(q*p)≤(c/p)*(u/q) ↔ v≤c*u := by
  have eq : (c/p)*(u/q)=(c*u)/(q*p) := by ring
  rw [eq,div_le_div_iff_of_pos_right (mul_pos hq hp)]

theorem count {k b : ℕ} (hk : 3≤k) (hb : 0 < b) (c : ℝ) (hc : 0<c) (J : ℕ) :
    log ((b:ℝ)/c)*(exceptional k b c J).card≤4*sqrt ((J:ℝ)*log (b:ℝ)) := by
  have hp : 0<(b:ℝ) := by exact_mod_cast hb
  have inverse : exp (-log ((b:ℝ)/c))=c/b := by
    rw [exp_neg,exp_log (div_pos hp hc),inv_div]
  have identify : slow k (fun j => b^j) (log ((b:ℝ)/c)) J=exceptional k b c J := by
    ext j
    simp only [slow,exceptional,mem_filter]
    apply and_congr_right
    intro _
    simp only [density,inverse,Nat.cast_pow]
    rw [pow_succ (b:ℝ)]
    exact cancel_scale hp (pow_pos hp _) _ _ c
  have h := slow_count hk (fun j => b^j) (fun j => pow_pos hb j)
    (fun j => ⟨b,pow_succ b j⟩) (log ((b:ℝ)/c)) J
  simpa only [identify,Nat.cast_pow,log_pow] using h

theorem zero_density {k b : ℕ} (hk : 3≤k) {c : ℝ} (hc : 0<c) (smaller : c<b) :
    Tendsto (fun J : ℕ => ((exceptional k b c J).card : ℝ)/J) atTop (𝓝 0) := by
  have hp : 0<(b:ℝ) := hc.trans smaller
  have hb : 0<b := by exact_mod_cast hp
  have denom : 0<log ((b:ℝ)/c) := log_pos ((one_lt_div hc).mpr smaller)
  let C := 4*sqrt (log (b:ℝ))/log ((b:ℝ)/c)
  have est (J : ℕ) (hJ : 0<J) : ((exceptional k b c J).card : ℝ)/J≤C/sqrt (J:ℝ) := by
    have realJ : 0<(J:ℝ) := by exact_mod_cast hJ
    have h := count hk hb c hc J
    rw [sqrt_mul realJ.le] at h
    have hcard : ((exceptional k b c J).card : ℝ)≤C*sqrt (J:ℝ) := by
      dsimp [C]
      rw [div_mul_eq_mul_div,le_div_iff₀ denom]
      nlinarith only [h]
    calc
      _ ≤ (C*sqrt (J:ℝ))/J := div_le_div_of_nonneg_right hcard realJ.le
      _ = C/sqrt (J:ℝ) := (div_eq_div_iff realJ.ne' (sqrt_pos.mpr realJ).ne').mpr (by
        rw [mul_assoc,←sq,sq_sqrt realJ.le])
  apply squeeze_zero' (Eventually.of_forall (fun J => by positivity))
    ((eventually_ge_atTop 1).mono (fun J hJ => est J (by omega)))
  exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem loss_31_of_101 (J : ℕ) :
    log ((101:ℝ)/31)*(exceptional 4 101 31 J).card≤4*sqrt ((J:ℝ)*log 101) :=
  count (by decide) (by decide) 31 (by norm_num) J

theorem density_31_of_101 :
    Tendsto (fun J : ℕ => ((exceptional 4 101 31 J).card : ℝ)/J) atTop (𝓝 0) :=
  zero_density (by decide) (by norm_num) (by norm_num)

#print axioms count
#print axioms zero_density
end Erdos142GeometricScales
