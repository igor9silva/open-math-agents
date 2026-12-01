import BoundsForAffineBranches101

namespace Erdos142AffineBranches.Example
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas Erdos142AffineNormal
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

def present : Finset G := {1, 5, 16, 20, 22, 23, 25, 33, 36, 37, 45, 47, 49, 54, 68, 69, 77, 79, 82}
def available : Finset G := {1, 5, 7, 8, 11, 15, 16, 20, 22, 23, 25, 28, 32, 33, 36, 37, 39, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 60, 66, 68, 69, 75, 77, 79, 82, 83, 89, 94, 99}

theorem moved_lower : 26 * lower half (moved present 1 32) (moved available 1 32) 31 +
    lower quarter (moved present 1 32) (moved available 1 32) 31 = 500 := by decide +kernel

theorem current_upper : 26 * min (upper half present available 31) (2 * upper quarter present available 31) +
    upper quarter present available 31 = 477 := by decide +kernel

theorem no_completion : ¬ ∃ B : Finset G, Canonical B ∧ B.card = 31 ∧ present ⊆ B ∧ B ⊆ available := by
  rintro ⟨B, best, size, selected, possible⟩
  have cut := competing_frame best selected possible 1 32 (by decide)
  rw [size, moved_lower, current_upper] at cut
  omega

#print axioms no_completion
end Erdos142AffineBranches.Example
