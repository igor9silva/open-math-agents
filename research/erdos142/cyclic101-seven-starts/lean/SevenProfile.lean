import SevenComplete
import SevenNormalization

namespace ParallelTriples.CyclicSeven
open Finset ParallelTriples101 ParallelTriples.CyclicNine

theorem seven_forces_small {A : Finset G} (safe : Free A) {s : G}
    (step : s ≠ 0) (many : 7 ≤ (starts A s).card) : A.card ≤ 31 :=
  at_most_thirty_one_with certified safe step many

theorem large_has_at_most_six {A : Finset G} (safe : Free A) (large : 32 ≤ A.card)
    {s : G} (step : s ≠ 0) : (starts A s).card ≤ 6 := by
  by_contra! many
  have bound := seven_forces_small safe step many
  omega

#print axioms seven_forces_small
#print axioms large_has_at_most_six
end ParallelTriples.CyclicSeven
