import EightComplete
import ExactFrontier

/-! The maximum is realized at every feasible size up to 31 and every fixed
nonzero step. The upper bound applies to every four-progression-free set. -/
namespace ParallelTriples.CyclicEight
open Finset ParallelTriples101 ParallelTriples.CyclicNine

theorem eight_forces_small {A : Finset G} (safe : Free A) {s : G}
    (step : s ≠ 0) (many : 8 ≤ (starts A s).card) : A.card ≤ 29 :=
  at_most_twenty_nine_with ParallelTriples.CyclicEight.certified safe step many

theorem fixed_step_profile (n : ℕ) (size : n ≤ 31) {s : G} (step : s ≠ 0) :
    IsGreatest {k : ℕ | ∃ A : Finset G, Free A ∧ A.card = n ∧ (starts A s).card = k}
      (maximum n) := by
  refine ⟨attained n size step, ?_⟩
  rintro k ⟨A, safe, sizeA, count⟩
  rw [←count, ←sizeA]
  exact upper_with ParallelTriples.CyclicEight.certified safe step

#print axioms eight_forces_small
#print axioms fixed_step_profile
end ParallelTriples.CyclicEight
