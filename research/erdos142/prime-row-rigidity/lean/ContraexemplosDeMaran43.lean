import LimiarDeMaranNoPlato
import FronteirasDePrefixos
import VarreduraDeLacunas

/-! Independent checks of entries printed in Table 3, page 900 of Maran,
Reddy, Sharma and Tripathi (2018). These entries contradict both upper
bounds in their Conjecture 4.3 as printed on the same page. -/
namespace Erdos142Adjacent
open Finset Erdos142HoleScan Erdos142MixedPlateau Erdos142PrefixFrontier Erdos142Seven
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000

private theorem cross {k c n : ℕ} (hk : 1 < k) (above : c ≤ holes k n)
    (below : holes k (n-1) < c) : w₂ k c=n := by
  have up:=(threshold hk).mpr above
  have prev : ¬ w₂ k c ≤ n-1 := fun h => below.not_ge ((threshold hk).mp h)
  omega

theorem three_three : w₂ 3 3=7 := by
  have lo : 4 ≤ r 3 6 := certified_lower (by decide) {1,2,4,5} (by decide) (by decide +kernel) (by decide)
  have hi : r 3 7 ≤ 4 := upper_of_search (t:=2) (by decide) (by decide +kernel)
  apply cross (by decide) <;> unfold holes <;> norm_num1 <;> omega

theorem three_four : w₂ 3 4=8 := by
  have lo : 4 ≤ r 3 7 := certified_lower (by decide) {1,2,4,5} (by decide) (by decide +kernel) (by decide)
  have hi : r 3 8 ≤ 4 := upper_of_search (t:=3) (by decide) (by decide +kernel)
  apply cross (by decide) <;> unfold holes <;> norm_num1 <;> omega

theorem four_four : w₂ 4 4=12 := by
  have lo : 8 ≤ r 4 11 := certified_lower (by decide) {1,2,3,5,6,8,9,10} (by decide) (by decide +kernel) (by decide)
  have hi : r 4 12 ≤ 8 := upper_of_search (t:=3) (by decide) (by decide +kernel)
  apply cross (by decide) <;> unfold holes <;> norm_num1 <;> omega

theorem four_five : w₂ 4 5=14 := by
  have lo : 9 ≤ r 4 13 := certified_lower (by decide) {1,2,3,6,7,8,10,11,13} (by decide) (by decide +kernel) (by decide)
  have hi : r 4 14 ≤ 9 := upper_of_search (t:=4) (by decide) (by decide +kernel)
  apply cross (by decide) <;> unfold holes <;> norm_num1 <;> omega

/-- Both upper bounds fail at the same admissible pair k=3, r=4. -/
theorem both_upper_bounds_fail :
    3 < w₂ 4 4-w₂ 3 4 ∧ 3 < w₂ 4 5-w₂ 3 4 := by rw [three_four,four_four,four_five];decide

#print axioms both_upper_bounds_fail
end Erdos142Adjacent
