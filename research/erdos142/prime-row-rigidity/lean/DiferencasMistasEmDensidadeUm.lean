import FrequenciaDosSaltosEntreComprimentos
import InverteAsLinhasMistas
import ExpoenteDoModulo

/-! For k=3 the differences in the two upper estimates of Maran et al.
Conjecture 4.3 tend to infinity in natural density. The same transfer
holds for every k≥3 given the density-zero statement of Szemerédi's
theorem for that k. Roth's theorem supplies the k=3 input in mathlib. -/
namespace Erdos142Adjacent
open Finset Filter Erdos142Seven Erdos142MixedPlateau Erdos142ScaleLoss
open scoped Topology
set_option maxHeartbeats 2400000

noncomputable def shortMixed (k a m X : ℕ) :=
  (range X).filter (fun c => w₂ (k+1) (c+a) < w₂ k c+m)

theorem count_short_mixed {k m t : ℕ} (hk : 1 < k) (tail : m ≤ r (k+1) t) (a X : ℕ) :
    (shortMixed k a m X).card ≤ 2*t*(1+r k (k*X)) := by
  classical
  let V:=shortMixed k a m X
  have sub : V.image (w₂ k) ⊆ shortGaps k m (k*X) := by
    intro n hn;obtain ⟨c,hc,rfl⟩:=mem_image.mp hn
    obtain ⟨cx,small⟩:=mem_filter.mp hc
    have bound:=(length_color_cap hk c).trans_lt (Nat.mul_lt_mul_of_pos_left (mem_range.mp cx) (by omega))
    have up:=color_mono (k:=k+1) (by omega) (Nat.le_add_right c a)
    have cmp:=adjacent_comparison hk c
    exact mem_filter.mpr ⟨mem_range.mpr bound,by omega⟩
  have inject : (V.image (w₂ k)).card=V.card := card_image_of_injective _ (different_colors hk)
  exact (inject ▸ card_le_card sub).trans (count_short_gaps hk tail (k*X))

private theorem negligible {k d : ℕ} (dp : 0 < d) (small : Tendsto (density k) atTop (𝓝 0))
    (A : ℕ → ℕ) (K : ℕ) (bound : ∀ X,A X ≤ K*(1+r k (d*X))) :
    Tendsto (fun X : ℕ => (A X:ℝ)/X) atTop (𝓝 0) := by
  have stretch : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n dp) tendsto_id
  have comp:=small.comp stretch
  have inv : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have upper:=tendsto_const_nhds (x:=(K:ℝ)) |>.mul (inv.add ((tendsto_const_nhds (x:=(d:ℝ))).mul comp))
  simp only [mul_zero,add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have reald : (0:ℝ) < d := by exact_mod_cast dp
    have realn : (0:ℝ) < n := by exact_mod_cast hn
    have numer : (A n:ℝ) ≤ (K:ℝ)*(1+r k (d*n)) := by exact_mod_cast bound n
    apply (div_le_div_of_nonneg_right numer realn.le).trans_eq
    change _ = (K:ℝ)*(1/n+d*density k (d*n))
    unfold density;push_cast;field_simp

/-- For each fixed gap threshold, the fraction of exceptional interval
sizes tends to zero. The sole analytic hypothesis is density zero of r_k. -/
theorem adjacent_gap_density {k : ℕ} (hk : 3 ≤ k) (small : Tendsto (density k) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun N : ℕ => ((shortGaps k m N).card:ℝ)/N) atTop (𝓝 0) := by
  let t:=3^m
  have tail : m ≤ r (k+1) t := Nat.lt_two_pow_self.le.trans (ProgressionProduct.cantor_lower (by omega) m)
  apply negligible (k:=k) (d:=1) (by decide) small _ (2*t)
  intro X;simpa only [one_mul] using count_short_gaps (by omega : 1 < k) tail X

/-- Adding a fixed number of colors to the longer row is allowed.
The cases a=0 and a=1 correspond to the two conjectured gaps. -/
theorem mixed_gap_density {k : ℕ} (hk : 3 ≤ k) (small : Tendsto (density k) atTop (𝓝 0)) (a m : ℕ) :
    Tendsto (fun X : ℕ => ((shortMixed k a m X).card:ℝ)/X) atTop (𝓝 0) := by
  let t:=3^m
  have tail : m ≤ r (k+1) t := Nat.lt_two_pow_self.le.trans (ProgressionProduct.cantor_lower (by omega) m)
  exact negligible (d:=k) (by omega) small _ (2*t) (count_short_mixed (by omega) tail a)

/-- Unconditional consecutive-length gap result for three and four terms. -/
theorem three_four_gap_density (m : ℕ) :
    Tendsto (fun N : ℕ => ((shortGaps 3 m N).card:ℝ)/N) atTop (𝓝 0) :=
  adjacent_gap_density (by decide) Erdos142Modulus.roth_zero m

/-- Unconditional disproof in density one of the two constant upper bounds
in the printed Conjecture 4.3, already for k=3. -/
theorem three_four_mixed_gap_density (a m : ℕ) :
    Tendsto (fun X : ℕ => ((shortMixed 3 a m X).card:ℝ)/X) atTop (𝓝 0) :=
  mixed_gap_density (by decide) Erdos142Modulus.roth_zero a m

#print axioms count_short_mixed
#print axioms mixed_gap_density
#print axioms three_four_gap_density
#print axioms three_four_mixed_gap_density
end Erdos142Adjacent
