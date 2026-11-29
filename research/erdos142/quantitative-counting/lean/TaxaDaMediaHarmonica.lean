import MediaHarmonicaDeRankin

/-! The full logarithmic-average error rate, with real logarithms at every
integer cutoff X ≥ 4. This is a Lean proof of the rate from Pollard--Codex. -/
namespace Erdos142MeanLoss
open Finset Filter Real Erdos142DyadicGrid
open scoped Topology
set_option maxHeartbeats 1900000

private theorem nat_log_le {n : ℕ} (hn : 0<n) : (Nat.log 2 n:ℝ)≤2*log (n:ℝ) := by
  have lo : (2:ℝ)^(Nat.log 2 n)≤n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have bound := log_le_log (by positivity) lo
  rw [log_pow] at bound
  nlinarith only [bound,mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n))]

theorem logarithmic_rate {k t : ℕ} (hk : 3≤k) (ht : 2^t<k) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 4≤X →
      harmonicLoss k X/log (X:ℝ) ≤ C*(1+log (log (X:ℝ)))*(log (X:ℝ))^(1/((t:ℝ)+1)-1) := by
  obtain ⟨K,pos,all⟩ := initial_rate hk ht
  refine ⟨28*K,by positivity,?_⟩
  intro X large
  let L := log (X:ℝ)
  let J := Nat.log 2 X+1
  let α := 1/((t:ℝ)+1)
  have αp : 0≤α := by dsimp [α]; positivity
  have αle : α≤1 := by dsimp [α]; apply (div_le_one (by positivity)).mpr; linarith only [Nat.cast_nonneg (α:=ℝ) t]
  have base := log_le_log (show 0<(2:ℝ)^2 by norm_num) (by exact_mod_cast large : (2:ℝ)^2≤X)
  rw [log_pow] at base
  have big : 1≤L := by dsimp [L]; norm_num at base; linarith only [base,log_two_bounds.1]
  have lp : 0<L := by linarith
  have ll := log_nonneg big
  have jj : (J:ℝ)≤3*L := by
    have b := nat_log_le (show 0<X by omega)
    dsimp [J]; push_cast; change _≤3*log (X:ℝ); dsimp [L] at big; linarith
  have jp : 0<(J:ℝ)+1 := by positivity
  have val : (J:ℝ)+1≤4*L := by linarith
  have lg := log_le_log jp val
  rw [log_mul (by norm_num) lp.ne'] at lg
  have smallLog : log (4:ℝ)≤2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num; linarith only [log_two_bounds.2]
  have lgj := nat_log_le (n:=J+1) (by omega)
  push_cast at lgj
  have outer : 1+(Nat.log 2 (J+1):ℝ)≤7*(1+log L) := by linarith only [lg,smallLog,lgj,ll]
  have raw := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) J) jj αp
  rw [Real.mul_rpow (by norm_num) lp.le] at raw
  have p₃ : (3:ℝ)^α≤3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(3:ℝ)) αle
  have yp : 0≤L^α := Real.rpow_nonneg lp.le _
  have y₁ : 1≤L^α := Real.one_le_rpow big αp
  have inner : 1+(J:ℝ)^α≤4*L^α := by
    nlinarith only [raw,mul_le_mul_of_nonneg_right p₃ yp,y₁]
  have prod := mul_le_mul outer inner (by positivity) (by linarith : 0≤7*(1+log L))
  have first := all X
  change harmonicLoss k X ≤ K*(1+(Nat.log 2 (J+1):ℝ))*(1+(J:ℝ)^α) at first
  change harmonicLoss k X/L ≤ 28*K*(1+log L)*L^(α-1)
  rw [rpow_sub_one lp.ne',←mul_div_assoc]
  apply (div_le_div_iff_of_pos_right lp).mpr
  nlinarith only [first,mul_le_mul_of_nonneg_left prod pos.le]

#print axioms logarithmic_rate
end Erdos142MeanLoss
