import JanelasEntreComprimentos

/-! The proportion of small gaps tends to zero uniformly over all
starting points (upper Banach density zero) and all extra colors. -/
namespace Erdos142Adjacent
open Filter Finset Erdos142Seven Erdos142ScaleLoss
open scoped Topology
set_option maxHeartbeats 2100000

private theorem vanishing_envelope {k d : ℕ} (dp : 0 < d)
    (small : Tendsto (density k) atTop (𝓝 0)) (K : ℕ) :
    Tendsto (fun X : ℕ => (K*(1+r k (d*X)):ℕ)/(X:ℝ)) atTop (𝓝 0) := by
  have stretch : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n dp) tendsto_id
  have comp:=small.comp stretch
  have inv : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have raw:=(tendsto_const_nhds (x:=(K:ℝ))).mul (inv.add ((tendsto_const_nhds (x:=(d:ℝ))).mul comp))
  simp only [mul_zero,add_zero] at raw
  apply raw.congr'
  filter_upwards [eventually_ge_atTop 1] with X pos
  have xp : (0:ℝ) < X := by exact_mod_cast pos
  have dp' : (0:ℝ) < d := by exact_mod_cast dp
  change (K:ℝ)*(1/X+d*density k (d*X))=_
  unfold density
  push_cast
  field_simp

/-- The length X controlling the exceptional fraction works for every
starting point B and every number a of extra colors simultaneously. -/
theorem uniform_windows {k : ℕ} (hk : 3 ≤ k) (small : Tendsto (density k) atTop (𝓝 0))
    (m : ℕ) {ε : ℝ} (ep : 0 < ε) : ∀ᶠ X : ℕ in atTop, ∀ B a : ℕ,
    ((gapWindow k m B X).card:ℝ)/X < ε ∧ ((mixedWindow k a m B X).card:ℝ)/X < ε := by
  let t:=3^m
  have tail : m ≤ r (k+1) t := Nat.lt_two_pow_self.le.trans (ProgressionProduct.cantor_lower (by omega) m)
  have small₁ := (vanishing_envelope (k:=k) (d:=1) (by decide) small (2*t)).eventually (gt_mem_nhds ep)
  have small₂ := (vanishing_envelope (k:=k) (d:=k) (by omega) small (2*t)).eventually (gt_mem_nhds ep)
  filter_upwards [small₁,small₂] with X h₁ h₂
  intro B a
  have low : (gapWindow k m B X).card ≤ 2*t*(1+r k (1*X)) := by
    simpa only [one_mul] using count_gap_window (by omega : 1<k) tail B X
  have up := count_mixed_window (by omega : 1<k) tail B a X
  constructor
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr low) (Nat.cast_nonneg X)).trans_lt h₁
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr up) (Nat.cast_nonneg X)).trans_lt h₂

/-- Unconditional for the transition from three to four terms. -/
theorem three_four_uniform_windows (m : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ B a : ℕ, ((gapWindow 3 m B X).card:ℝ)/X < ε ∧
      ((mixedWindow 3 a m B X).card:ℝ)/X < ε :=
  uniform_windows (by decide) Erdos142Modulus.roth_zero m ep

#print axioms uniform_windows
#print axioms three_four_uniform_windows
end Erdos142Adjacent
