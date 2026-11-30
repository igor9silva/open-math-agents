import RotacoesCiclicas

/-! A cyclic 30-point digit set supported in [0,70] and its interval inequality. -/
namespace Erdos142NarrowThirty
open Erdos142CyclicWords

def word : ℕ := 1284510163447547216823

theorem four_free : window 101 word 7 0 = true := by decide +kernel

theorem thirty : (digits 71 word).card = 30 := by decide +kernel

theorem interval (t : ℕ) :
    30 * Set.IsAPOfLengthFree.maxCard 4 t ≤
      Set.IsAPOfLengthFree.maxCard 4 ((t-1)*101+71) := by
  have h := transfer (n := 101) (W := word) (L := 70) (level := 7)
    (by decide) (by decide) four_free t
  change (digits 71 word).card * _ ≤ _ at h
  rwa [thirty] at h

#print axioms interval
end Erdos142NarrowThirty
