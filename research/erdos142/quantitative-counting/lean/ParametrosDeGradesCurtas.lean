import RefinosSucessivos

/-! Concrete polylogarithmic grid widths and elementary fingerprint costs. -/
namespace Erdos142RepeatedGrids
open Filter Real Erdos142Seven Erdos142MovingWindows Erdos142DyadicGrid Erdos142TwoRounds
open scoped Topology
set_option maxHeartbeats 2100000

def terminal (k j : ℕ) := 128*k+1+Nat.log 2 (j+1)

theorem terminal_power (k j : ℕ) : j+1 ≤ 2^(terminal k j) := by
  apply (Nat.lt_pow_succ_log_self (by decide : 1<2) (j+1)).le.trans
  exact Nat.pow_le_pow_right (by decide) (by unfold terminal; omega)

theorem terminal_room (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, 64*k*terminal k j ≤ j := by
  let e := fun j : ℕ => Nat.log 2 (j+1)
  have goes : Tendsto e atTop atTop := (level_atTop (by decide : 1<2)).comp (tendsto_add_atTop_nat 1)
  let C := 64*k*(128*k+2)+1
  have cp : 0<(C:ℝ) := by dsimp [C]; positivity
  have dec := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)).comp goes
  filter_upwards [goes.eventually_ge_atTop 1,dec.eventually_lt_const (one_div_pos.mpr cp)] with j pos small
  change (e j:ℝ)^1/(2:ℝ)^(e j)<1/(C:ℝ) at small
  rw [pow_one] at small
  have bound : C*e j<2^(e j) := by
    have h := (div_lt_div_iff₀ (by positivity : 0<(2:ℝ)^(e j)) cp).mp small
    rw [one_mul,mul_comm] at h
    exact_mod_cast h
  have size : 2^(e j) ≤ j+1 := Nat.pow_log_le_self 2 (by omega)
  have h : 128*k+1 ≤ (128*k+1)*e j := by simpa using Nat.mul_le_mul_left (128*k+1) pos
  have linear : 64*k*terminal k j ≤ C*e j := calc
    _ ≤ (64*k)*((128*k+1)*e j+e j) := Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)
    _ ≤ C*e j := by dsimp [C]; nlinarith only [Nat.zero_le (e j)]
  omega

theorem poly_le_extremal {k : ℕ} (hk : 3≤k) :
    ∀ᶠ n : ℕ in atTop, (Nat.log 2 n+1)^3 ≤ r k n := by
  let j := Nat.log 2
  let t := fun n : ℕ => j n/2
  have lim : Tendsto t atTop atTop := tendsto_atTop.mpr (fun b =>
    ((level_atTop (by decide : 1<2)).eventually_ge_atTop (2*b)).mono (fun n h => by
      change b ≤ Nat.log 2 n/2
      omega))
  have decay := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ)<2)).comp lim
  filter_upwards [lim.eventually_ge_atTop 1,decay.eventually_lt_const (by norm_num : (0:ℝ)<1/64),
    eventually_ge_atTop 1] with n tp small hn
  change (t n:ℝ)^3/(2:ℝ)^(t n)<1/64 at small
  have nat : (4*t n)^3 ≤ 2^(t n) := by
    have h := (div_lt_div_iff₀ (by positivity : 0<(2:ℝ)^(t n)) (by norm_num : (0:ℝ)<64)).mp small
    exact_mod_cast (by nlinarith only [h] : (4*(t n:ℝ))^3≤(2:ℝ)^(t n))
  have rel : j n+1≤4*t n := by dsimp [t] at tp ⊢; omega
  have cap : 3^(t n) ≤ n := calc
    _ ≤ (2^2)^(t n) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*t n) := (pow_mul ..).symm
    _ ≤ 2^(j n) := Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
    _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact (Nat.pow_le_pow_left rel 3).trans (nat.trans ((ProgressionProduct.cantor_lower hk (t n)).trans
    (ProgressionProduct.maxCard_monotone k cap)))

theorem log_interval {n : ℕ} :
    log ((n:ℝ)+1) ≤ (Nat.log 2 n+1:ℕ) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have cast : (n:ℝ)+1≤(2:ℝ)^(Nat.log 2 n+1) := by exact_mod_cast (show n+1≤_ from h)
  have l := log_le_log (by positivity) cast
  rw [log_pow] at l
  simpa using l.trans (mul_le_mul_of_nonneg_left log_two_bounds.2 (Nat.cast_nonneg (α:=ℝ) _))

theorem small_rate {j u : ℕ} (dom : j+1≤2^u) (d : ℕ) :
    rate (d*u)*(j+1:ℕ)^d ≤ 1 := by
  have b : ((j+1:ℕ):ℝ)^d ≤ (2:ℝ)^(d*u) := by
    rw [Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast dom) _
  unfold rate
  simpa only [one_div,inv_mul_cancel₀ (by positivity : (2:ℝ)^(d*u)≠0)] using
    mul_le_mul_of_nonneg_left b (by positivity : 0≤((2:ℝ)^(d*u))⁻¹)

#print axioms terminal_room
#print axioms poly_le_extremal
end Erdos142RepeatedGrids
