import SomaDosRepresentantes
import PequenosFatoresDosPassos

/-! Counting the available last representatives below an arbitrary
cutoff, and measuring the small-prime reservoir in binary units. -/
namespace Erdos142Adaptive
open Finset
set_option maxHeartbeats 2200000

theorem pool_density (p L X : ℕ) {k : ℕ} (kp : 0 < k) :
    L*((pool p L k).filter (fun r => r ≤ X)).card ≤ 10240*k*X := by
  let S:=(pool p L k).filter (fun r => r ≤ X)
  by_cases ne : S.Nonempty
  · obtain ⟨r,hr⟩:=ne
    obtain ⟨incl,rx⟩:=mem_filter.mp hr
    obtain ⟨h,_,rh⟩:=mem_biUnion.mp incl
    have rpos:=(shell_info (leader_info rh)).1.pos
    have xp : X≠0 := by omega
    have sub : S⊆(range (X.log2+1)).biUnion (leaders p L k) := by
      intro q hq;obtain ⟨base,lim⟩:=mem_filter.mp hq
      obtain ⟨i,_,hi⟩:=mem_biUnion.mp base
      have cutoff:=((shell_info (leader_info hi)).2.2.1).trans lim
      exact mem_biUnion.mpr ⟨i,mem_range_succ_iff.mpr ((Nat.le_log2 xp).mpr cutoff),hi⟩
    have bound:=Nat.mul_le_mul_left L ((card_le_card sub).trans card_biUnion_le)
    rw [mul_sum] at bound
    have vol:=bound.trans (sum_le_sum (fun i _ => (leader_volume p L i kp).2))
    rw [←mul_sum] at vol
    have geo (n : ℕ) : (∑ i∈range n,(2:ℕ)^i)+1=2^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ,pow_succ];omega
    have geom:=geo (X.log2+1)
    rw [pow_succ] at geom
    have le:=Nat.log2_self_le xp
    have small : ∑ i∈range (X.log2+1),(2:ℕ)^i ≤ 2*X := by omega
    exact vol.trans ((Nat.mul_le_mul_left (5120*k) small).trans_eq (by ring))
  · change L*S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne];simp

theorem reservoir_binary (y : ℕ) : reservoir y ≤ 2^(32*y) := by
  have pos : 0 < reservoir y := pow_pos (Nat.lcmUpto_pos _) _
  have upper:=reservoir_height y
  have ln4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  rw [ln4] at upper
  have c : 4*(2*Real.log 2+4) ≤ 32*Real.log 2 := by linarith [Real.log_two_gt_d9]
  have comp:=upper.trans (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg y))
  have logpow : Real.log ((2:ℝ)^(32*y))=(32*Real.log 2)*(y:ℝ) := by rw [Real.log_pow];push_cast;ring
  rw [←logpow] at comp
  exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast pos) (by positivity)).mp comp

#print axioms pool_density
#print axioms reservoir_binary
end Erdos142Adaptive
