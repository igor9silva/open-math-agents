import StepPeriod

namespace ParallelRows.Menus
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 150000

/-- All menu counts agree at paired even and odd target lengths. -/
theorem paired_counts {m : ℕ} (hm : 2 ≤ m) (H : ℕ) :
    (failed (2*m) H).card = (failed (2*m+1) H).card := by
  rw [failure_count (show 3≤2*m by omega),failure_count (show 3≤2*m+1 by omega)]
  rw [show (2*m)/2=m by omega,show (2*m+1)/2=m by omega]

theorem four_at_period : (failed 4 24).card=168 := by
  rw [failure_count (by decide : 3≤4)]
  decide +kernel

theorem periods_six (p : ℕ) : (∀ H, increase 6 (H+p) = increase 6 H) ↔ 120 ∣ p := by
  have h : periodLength 6 = 120 := by decide +kernel
  simpa only [h] using periods_iff (k:=6) (p:=p) (by decide)

#print axioms paired_counts
#print axioms four_at_period
#print axioms periods_six
end ParallelRows.Menus
