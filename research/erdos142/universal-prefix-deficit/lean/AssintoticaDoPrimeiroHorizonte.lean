import PrimeiroHorizonteIncompativel

namespace Erdos142FirstHorizon
open Filter Topology Erdos142DivisorLoss
set_option maxHeartbeats 1000000

noncomputable def normalized (k : ℕ) : ℝ := firstFailure k / ((index k:ℝ)*k)

theorem normalized_bounds {k : ℕ} (hk : 5 ≤ k) :
    1-1/(k:ℝ) < normalized k ∧ normalized k ≤ 1 := by
  have km : 1 ≤ k := by omega
  have pk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have pq : 0 < (index k:ℝ) := by exact_mod_cast Nat.minFac_pos (oddSide k)
  have den := mul_pos pq pk
  have lo := lower (by omega : 3 ≤ k)
  have lowerR : (index k:ℝ)*((k:ℝ)-1) < firstFailure k := by
    have h : ((index k*(k-1):ℕ):ℝ) < firstFailure k := by exact_mod_cast lo
    simpa only [Nat.cast_mul,Nat.cast_sub km,Nat.cast_one] using h
  have upperR : (firstFailure k:ℝ) ≤ (index k:ℝ)*k := by
    exact_mod_cast upper (by omega : 3 ≤ k) (by omega)
  have eq : (1-1/(k:ℝ))*((index k:ℝ)*k)=(index k:ℝ)*((k:ℝ)-1) := by field_simp
  exact ⟨(lt_div_iff₀ den).mpr (eq.trans_lt lowerR),(div_le_iff₀ den).mpr (by simpa using upperR)⟩

theorem first_horizon_asymptotic : Tendsto normalized atTop (𝓝 1) := by
  have low : Tendsto (fun k : ℕ => 1-1/(k:ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low (tendsto_const_nhds (x:=(1:ℝ)))
  · filter_upwards [eventually_ge_atTop 5] with k hk using (normalized_bounds hk).1.le
  · filter_upwards [eventually_ge_atTop 5] with k hk using (normalized_bounds hk).2

#print axioms normalized_bounds
#print axioms first_horizon_asymptotic
end Erdos142FirstHorizon
