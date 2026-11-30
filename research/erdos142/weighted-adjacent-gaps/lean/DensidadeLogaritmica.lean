import RegularidadeDeBlocos
import MassaDiadica

/-! A fixed dilation grows almost linearly outside an exceptional set of
logarithmic density zero. This concerns the unrestricted interval extremum.
We use the harmonic mass of 1 ≤ n < N and normalize by log N. -/
namespace Erdos142LogDensity
open Finset Real Filter Erdos142Seven Erdos142ScaleBlocks Erdos142DyadicMass
open scoped Topology
set_option maxHeartbeats 2200000

def Slow (k p : ℕ) (c : ℝ) (n : ℕ) := (r k (p*n):ℝ) ≤ c*r k n

theorem mass_nonneg (P : ℕ → Prop) (N : ℕ) : 0 ≤ mass P N := by
  classical
  apply sum_nonneg
  intro n _
  split_ifs <;> positivity

theorem all_cutoffs (P : ℕ → Prop)
    (h : Tendsto (fun J : ℕ => mass P (2^J)/J) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => mass P N/log (N:ℝ)) atTop (𝓝 0) := by
  let J (N : ℕ) := Nat.log 2 N+1
  have goes : Tendsto J atTop atTop := tendsto_atTop.mpr (fun b =>
    (eventually_ge_atTop (2^b)).mono (fun N high => (Nat.le_log_of_pow_le (by decide) high).trans (Nat.le_succ _)))
  have lim : Tendsto (fun N : ℕ => (2/log 2)*(mass P (2^J N)/J N)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (h.comp goes).const_mul (2/log 2)
  have lpos : 0 < log 2 := log_pos (by norm_num)
  have upper (N : ℕ) (large : 2 ≤ N) : mass P N/log (N:ℝ) ≤ (2/log 2)*(mass P (2^J N)/J N) := by
    let j := Nat.log 2 N
    have jj : 1 ≤ j := Nat.le_log_of_pow_le (by decide) (by simpa using large)
    have npos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have logN : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
    have power : (2:ℝ)^j ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    have ratio := log_le_log (by positivity : 0 < (2:ℝ)^j) power
    rw [log_pow] at ratio
    have shift : (J N:ℝ)=(j:ℝ)+1 := by simp [J,j]
    have den : log 2*(J N:ℝ) ≤ 2*log (N:ℝ) := by
      rw [shift]
      nlinarith only [ratio,mul_le_mul_of_nonneg_right (by exact_mod_cast jj : (1:ℝ) ≤ j) lpos.le]
    have dj : 0 < (J N:ℝ) := by rw [shift]; positivity
    have growth := mono P (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
    rw [div_mul_div_comm,div_le_div_iff₀ logN (mul_pos lpos dj)]
    calc
      _ ≤ mass P (2^J N)*(2*log (N:ℝ)) :=
        mul_le_mul growth den (mul_pos lpos dj).le (mass_nonneg _ _)
      _ = _ := by ring
  apply squeeze_zero' ((eventually_ge_atTop 2).mono (fun N big => ?_))
    ((eventually_ge_atTop 2).mono (fun N big => upper N big)) lim
  exact div_nonneg (mass_nonneg _ _) (log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))

theorem fixed_dilation {k p : ℕ} {c : ℝ} (hk : 3 ≤ k) (hc : 0 < c) (small : c < p) :
    Tendsto (fun N : ℕ => mass (Slow k p c) N/log (N:ℝ)) atTop (𝓝 0) := by
  classical
  have realp : 0 < (p:ℝ) := hc.trans small
  have pos : 0 < p := by exact_mod_cast realp
  let H := 2*p
  have fits : 2*p ≤ 2^H := (show H < 2^H from Nat.lt_two_pow_self).le
  have count (J : ℕ) : mass (Slow k p c) (2^J) ≤ (blocks k 2 H (c/p) J).card :=
    dyadic (Slow k p c) (Uneven k 2 H (c/p))
      (fun _ _ low high slow => dilation_detect pos fits low high slow) J
  apply all_cutoffs
  refine squeeze_zero' (Eventually.of_forall (fun J => div_nonneg (mass_nonneg _ _) (by positivity)))
    (Eventually.of_forall (fun J => div_le_div_of_nonneg_right (count J) (by positivity))) ?_
  exact blocks_zero_density hk (by decide) (div_pos hc realp) ((div_lt_one realp).mpr small)

theorem bounds_31_of_101 (J : ℕ) :
    log 2*mass (Slow 4 101 31) (2^J) ≤ 2*log 2+48*sqrt (((J+12:ℕ):ℝ)*log 2) := by
  classical
  have margin : (1+1/(2:ℝ)^2)^2*(31/101:ℝ) ≤ exp (-log 2) := by
    rw [exp_neg,exp_log (by norm_num : 0 < (2:ℝ))]; norm_num
  have bound := block_count (k:=4) (b:=2) (L:=2) (H:=8) (c:=31/101) (s:=log 2)
    (by decide) (by decide) (by norm_num) (log_nonneg (by norm_num)) margin J
  have count : mass (Slow 4 101 31) (2^J) ≤ (blocks 4 2 8 (31/101) J).card :=
    dyadic _ (Uneven 4 2 8 (31/101))
      (fun _ _ low high slow => dilation_detect (p:=101) (by decide) (by decide) low high slow) J
  have scale := mul_le_mul_of_nonneg_left count (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  apply scale.trans
  change log 2*((blocks 4 2 8 (31/101) J).card:ℝ) ≤ log 2*2+12*(4*sqrt (((J+12:ℕ):ℝ)*log 2)) at bound
  linarith only [bound]

theorem density_31_of_101 :
    Tendsto (fun N : ℕ => mass (Slow 4 101 31) N/log (N:ℝ)) atTop (𝓝 0) :=
  fixed_dilation (by decide) (by norm_num) (by norm_num)

#print axioms fixed_dilation
#print axioms bounds_31_of_101
end Erdos142LogDensity
