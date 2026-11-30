import VolumeDosGruposDiadicos
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Summing the two dyadic bounds. The density bound counts the possible
last representative at a specified scale; the shared harmonic estimate
controls all previously chosen representatives with multiplicity. -/
namespace Erdos142Adaptive
open Finset
set_option maxHeartbeats 2400000

noncomputable def pool (p L k : ℕ) := (range L).biUnion (leaders p L k)

theorem leader_info {p L k h r : ℕ} (hr : r∈leaders p L k h) : r∈shell p L h := by
  obtain ⟨q,hq,rfl⟩:=mem_image.mp hr
  exact (representative_spec hq).1

theorem pool_disjoint (p L k : ℕ) (S : Finset ℕ) :
    (S:Set ℕ).PairwiseDisjoint (leaders p L k) := by
  intro h hh j hj ne
  apply disjoint_left.mpr
  intro r rh rj
  exact ne ((mem_filter.mp (leader_info rh)).2.2.symm.trans (mem_filter.mp (leader_info rj)).2.2)

theorem mixed_harmonic {L k : ℕ} (lp : 0 < L) (kp : 0 < k)
    {a : ℕ → ℝ} {C D : ℝ} (cp : 0 ≤ C) (dp : 0 ≤ D)
    (dense : ∀ h,h < L → a h ≤ C*k/L) (rare : ∀ h,h < L → a h ≤ D/(h+1)) :
    ∑ h∈range L,a h ≤ C+D*(1+Real.log k) := by
  let m:=L/k
  have ml : m ≤ L := Nat.div_le_self ..
  have mlk : m*k ≤ L := Nat.div_mul_le_self ..
  have lr : 0 < (L:ℝ) := by exact_mod_cast lp
  have kr : 0 < (k:ℝ) := by exact_mod_cast kp
  have mr : 0 < ((m:ℝ)+1) := by positivity
  have first : ∑ h∈range m,a h ≤ C := calc
    _ ≤ ∑ _h∈range m,C*k/L := sum_le_sum (fun h hh => dense h ((mem_range.mp hh).trans_le ml))
    _ = C*((m:ℝ)*k)/L := by simp;ring
    _ ≤ _ := (div_le_iff₀ lr).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast mlk) cp)
  have harmonicSum (n : ℕ) : (∑ h∈range n,(1:ℝ)/(h+1))=harmonic n := by
    simp [harmonic,one_div]
  have cover : L < (m+1)*k :=
    (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self m)
  have rat : (L:ℝ)/((m:ℝ)+1) ≤ k := by
    apply (div_le_iff₀ mr).mpr
    exact_mod_cast (show L ≤ k*(m+1) by rw [Nat.mul_comm];exact cover.le)
  have ratio:=Real.log_le_log (div_pos lr mr) rat
  rw [Real.log_div lr.ne' mr.ne'] at ratio
  have hi:=harmonic_le_one_add_log L
  have lo:=log_add_one_le_harmonic m
  push_cast at lo
  have tail : ∑ h∈Ico m L,a h ≤ D*(1+Real.log k) := calc
    _ ≤ ∑ h∈Ico m L,D*(1/(h+1)) := sum_le_sum (fun h hh => by simpa [div_eq_mul_inv] using rare h (mem_Ico.mp hh).2)
    _ = D*((harmonic L:ℝ)-harmonic m) := by rw [←mul_sum,sum_Ico_eq_sub _ ml,harmonicSum,harmonicSum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) dp
  rw [←sum_range_add_sum_Ico a ml]
  exact add_le_add first tail

theorem pool_reciprocals (p : ℕ) {L k : ℕ} (lp : 0 < L) (kp : 0 < k) :
    ∑ r∈pool p L k,(1:ℝ)/r ≤ 5120+8*(1+Real.log k) := by
  unfold pool;rw [sum_biUnion (pool_disjoint ..)]
  have locals (h : ℕ) :
      ∑ r∈leaders p L k h,(1:ℝ)/r ≤ ((leaders p L k h).card:ℝ)/(2^h:ℝ) := calc
    _ ≤ ∑ _r∈leaders p L k h,(1:ℝ)/(2^h:ℝ) := by
      apply sum_le_sum;intro r hr
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (shell_info (leader_info hr)).2.2.1)
    _ = _ := by simp [div_eq_mul_inv]
  apply mixed_harmonic lp kp (by norm_num) (by norm_num)
  · intro h _;apply (locals h).trans
    have cap := (leader_volume p L h kp).2
    apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast lp)).mpr
    exact_mod_cast (show (leaders p L k h).card*L ≤ 5120*k*2^h by rwa [Nat.mul_comm (leaders p L k h).card])
  · intro h _;apply (locals h).trans
    have cap := (leader_volume p L h kp).1
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast (show (leaders p L k h).card*(h+1) ≤ 8*2^h by rwa [Nat.mul_comm (leaders p L k h).card])

#print axioms pool_reciprocals
end Erdos142Adaptive
