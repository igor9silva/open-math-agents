import ContagemNaMeiaGrade
import LimiarDeMaranNoPlato

/-! Unconditional effective lower bound for the unrestricted first
increase of r_p after p(p-1). The asymptotic lower-bound strategy is
555tery's research log 11. Covering only the first half of the physical
rows suffices and avoids reflecting the nonaffine continuation. -/
namespace Erdos142Continuation
open Erdos142Newton Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal Erdos142Seven
open Erdos142MixedPlateau Erdos142FirstHorizon Erdos142PrimePlateau
set_option maxHeartbeats 2600000

theorem effective_log_plateau {p j : ℕ} (prime : p.Prime) (big : 2^192 ≤ p) (hj : 1 ≤ j)
    (scale : (2*(max (2^40) (66*bits p)+195*bits p)+4)*j ≤ p) :
    r p (p*(p-1)+j)=(p-1)^2 := by
  let T:=max (2^40) (66*bits p)
  let W:=T+195*bits p
  change (2*W+4)*j ≤ p at scale
  have units : (2*W+4)*j=2*(j*W)+4*j := by ring
  have cost : j*T+195*bits p*(j-1) ≤ j*W := by
    have le:=Nat.mul_le_mul_left (195*bits p) (Nat.sub_le j 1)
    dsimp only [W];rw [Nat.mul_add,Nat.mul_comm j (195*bits p)];omega
  apply plateau_of_no_transversal prime
  intro H fit hit budget
  have lower := half_grid_transfer (H:=H) (j:=j) (T:=T) big (by omega) (le_max_left ..) (le_max_right ..) fit hit budget
  omega

theorem effective_log_wait {p j : ℕ} (prime : p.Prime) (big : 2^192 ≤ p) (hj : 1 ≤ j)
    (scale : (2*(max (2^40) (66*bits p)+195*bits p)+4)*j ≤ p) :
    j < firstFailure p-p*(p-1) := by
  have fixed := effective_log_plateau prime big hj scale
  have start_ : start p ≤ p*(p-1)+j := by dsimp [start];rw [mul_comm (p-1) p];omega
  have threshold := plateau_anywhere prime (by omega) start_
  omega

theorem log_wait {p : ℕ} (prime : p.Prime) (big : 2^192 ≤ p) (onset : 2^40 ≤ 66*bits p) :
    p < 526*bits p*(firstFailure p-p*(p-1)) := by
  let D:=firstFailure p-p*(p-1)
  have val := start_value prime
  have edge := plateau_anywhere prime (by omega : 3 ≤ p) (le_rfl : start p ≤ start p)
  have base : start p=p*(p-1) := by simp [start,Nat.mul_comm]
  have one : 1 ≤ D := by dsimp only [D];omega
  have lp : 0 < bits p := Nat.zero_lt_succ _
  by_contra! small
  have factor : 2*(max (2^40) (66*bits p)+195*bits p)+4 ≤ 526*bits p := by
    rw [max_eq_right onset];omega
  have bad := effective_log_wait prime big one ((Nat.mul_le_mul_right D factor).trans small)
  exact (lt_irrefl D) bad

theorem natural_log_wait {p : ℕ} (prime : p.Prime) (big : 2^192 ≤ p) (onset : 2^40 ≤ 66*bits p) :
    (p:ℝ) < 800*((firstFailure p-p*(p-1):ℕ):ℝ)*Real.log p := by
  have pp:=prime.pos
  have expo := (Nat.le_log2 pp.ne').mpr big
  have result := log_wait prime big onset
  let D:=firstFailure p-p*(p-1)
  have lt : (p:ℝ) < 526*(bits p:ℝ)*(D:ℝ) := by exact_mod_cast result
  have rlow : (2:ℝ)^p.log2 ≤ p := by exact_mod_cast Nat.log2_self_le pp.ne'
  have loglow := Real.log_le_log (by positivity) rlow
  rw [Real.log_pow] at loglow
  have rlog : (192:ℝ) ≤ p.log2 := by exact_mod_cast expo
  have ln := Real.log_two_gt_d9
  have good := mul_le_mul_of_nonneg_left ln.le (show 0 ≤ (p.log2:ℝ) by positivity)
  have bound : 526*(bits p:ℝ) ≤ 800*Real.log p := by
    simp only [bits,Nat.cast_add,Nat.cast_one];nlinarith only [rlog,loglow,good]
  have lim:=mul_le_mul_of_nonneg_right bound (show 0 ≤ (D:ℝ) by positivity)
  change (p:ℝ) < 800*(D:ℝ)*Real.log p
  nlinarith only [lt,lim]

#print axioms effective_log_plateau
#print axioms log_wait
#print axioms natural_log_wait
end Erdos142Continuation
