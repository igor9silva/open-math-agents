import JanelasMoveis

/-! Moving-window logarithmic density. Behrend gives an unconditional
window of order (log N)^(1/3) dyadic exponents. A cubic-root Rankin bound
gives a window of order sqrt(log N), which is needed for supersaturation. -/
namespace Erdos142MovingWindows
open Finset Real Filter Erdos142Seven Erdos142ScaleLoss Erdos142ScaleBlocks Erdos142MovingBudget
  Erdos142DyadicMass Erdos142LogDensity
open scoped Topology
set_option maxHeartbeats 2200000

theorem level_atTop {b : ℕ} (hb : 1 < b) : Tendsto (Nat.log b) atTop atTop :=
  tendsto_atTop.mpr (fun z => (eventually_ge_atTop (b^z)).mono (fun _ high => Nat.le_log_of_pow_le hb high))

theorem scale_atTop : Tendsto (fun J : ℕ => (scale J:ℝ)) atTop atTop := by
  have lev : Tendsto (fun J : ℕ => Nat.log 4096 J+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (level_atTop (by decide : 1 < 4096))
  simpa only [scale,Nat.cast_pow,Nat.cast_ofNat,Function.comp_def] using
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp lev

theorem moving_zero {k h a : ℕ} (hk : 3 ≤ k) (hpos : 1 ≤ h) (hsmall : h ≤ 6) (balance : h+a=10)
    (C : ℝ) (C₀ : 0 ≤ C) (growth : ∀ q : ℕ, 2 ≤ q → budget k 2 (2*q^12) ≤ C*(q:ℝ)^a) :
    Tendsto (fun N : ℕ => mass (bad k h) N/log (N:ℝ)) atTop (𝓝 0) := by
  let B := 16+100*C
  have b₀ : 0 ≤ B := by dsimp [B]; positivity
  have bound (J : ℕ) (jp : 0 < J) : mass (bad k h) (2^J)/J ≤ (4096*B)/(scale J:ℝ) := by
    let t := Nat.log 4096 J
    let q := scale J
    have qp : 0 < (q:ℝ) := by dsimp [q,scale]; positivity
    have realJ : 0 < (J:ℝ) := by exact_mod_cast jp
    have eq : q^12=4096^(t+1) := by
      unfold q scale
      rw [←pow_mul,Nat.mul_comm (Nat.log 4096 J+1) 12,pow_mul]
      rfl
    have larger : J ≤ 4096^(t+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 4096) J).le
    have smaller : q^12 ≤ 4096*J := by
      rw [eq,pow_succ',Nat.mul_le_mul_left_iff (by decide)]
      exact Nat.pow_log_le_self 4096 jp.ne'
    have realSize : (q:ℝ)^12 ≤ 4096*(J:ℝ) := by exact_mod_cast smaller
    have m := (mono (bad k h) (Nat.pow_le_pow_right (by decide : 0 < 2) larger)).trans
      (stage_mass hk hpos hsmall balance C C₀ growth t)
    change mass (bad k h) (2^J) ≤ B*((2:ℝ)^(t+1))^11 at m
    have r : (q:ℝ)=(2:ℝ)^(t+1) := by simp [q,scale,t]
    rw [←r] at m
    apply (div_le_div_iff₀ realJ qp).mpr
    calc
      _ ≤ (B*(q:ℝ)^11)*q := mul_le_mul_of_nonneg_right m qp.le
      _ = B*(q:ℝ)^12 := by ring
      _ ≤ B*(4096*J) := mul_le_mul_of_nonneg_left realSize b₀
      _ = _ := by ring
  apply all_cutoffs
  apply squeeze_zero' (Eventually.of_forall (fun J => div_nonneg (mass_nonneg _ _) (by positivity)))
    ((eventually_ge_atTop 1).mono (fun J hj => bound J (by omega)))
  exact tendsto_const_nhds.div_atTop scale_atTop

theorem behrend_growth {k : ℕ} (hk : 3 ≤ k) (q : ℕ) : budget k 2 (2*q^12) ≤ 8*(q:ℝ)^6 := by
  have lower := log_le_log (exp_pos _) (behrend_density hk (2^(2*q^12)) (by positivity))
  rw [log_exp,Nat.cast_pow,log_pow] at lower
  change -4*sqrt (((2*q^12:ℕ):ℝ)*log 2) ≤ log (D k 2 (2*q^12)) at lower
  have logle : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ref : ((2*q^12:ℕ):ℝ)*log 2 ≤ (2*(q:ℝ)^6)^2 := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left logle (by positivity : 0 ≤ 2*(q:ℝ)^12),
      show 0 ≤ (q:ℝ)^12 by positivity]
  have root := sqrt_le_sqrt ref
  rw [sqrt_sq (by positivity : 0 ≤ 2*(q:ℝ)^6)] at root
  unfold budget
  linarith

theorem behrend_moving {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun N : ℕ => mass (bad k 4) N/log (N:ℝ)) atTop (𝓝 0) :=
  moving_zero (a:=6) hk (by decide) (by decide) (by decide) 8 (by norm_num) (fun q _ => behrend_growth hk q)

/-- The one-dimensional lower-bound input supplied by Rankin for k ≥ 5. -/
def RankinBound (k : ℕ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
  -log (density k n) ≤ C*(log (n:ℝ))^(1/3:ℝ)

theorem rankin_moving {k : ℕ} (hk : 3 ≤ k) (input : RankinBound k) :
    Tendsto (fun N : ℕ => mass (bad k 6) N/log (N:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,growth⟩ := input
  have lpos : 0 ≤ log 2 := log_nonneg (by norm_num)
  apply moving_zero (a:=4) hk (by decide) (by decide) (by decide)
    (C*(2*log 2)^(1/3:ℝ)) (by positivity)
  intro q hq
  have npos : 2 ≤ 2^(2*q^12) := by
    have xp : 1 ≤ 2*q^12 := by have := Nat.one_le_pow 12 q (show 0 < q by omega); omega
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) xp)
  have shape : log ((2^(2*q^12):ℕ):ℝ)=(2*log 2)*((q:ℝ)^4)^3 := by
    rw [Nat.cast_pow,log_pow]; push_cast; ring
  have power : (((q:ℝ)^4)^3)^(1/3:ℝ)=(q:ℝ)^4 := by
    simpa only [one_div,Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (x:=(q:ℝ)^4) (n:=3) (by positivity) (by decide)
  have bound := growth (2^(2*q^12)) npos
  rw [shape,Real.mul_rpow (by positivity) (by positivity),power] at bound
  exact bound.trans_eq (by ring)

#print axioms moving_zero
#print axioms behrend_moving
#print axioms rankin_moving
end Erdos142MovingWindows
