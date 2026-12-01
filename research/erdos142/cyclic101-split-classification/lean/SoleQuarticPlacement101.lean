import SplitClassificationTrees101

/-! The explicit normalized 31-set on page 15 of the quartic catalogue. -/
namespace Erdos142SolePlacement
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142SquareExamples Erdos142Classes Erdos142ClassOrbits Erdos142SplitTrees
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def soleMask : ℕ := 1129532034263330441513347888914

theorem sole_known : decoded soleMask ∈ family univ :=
  affine_model soleMask 6 1 80 (by decide) (by decide +kernel)

theorem sole_free : Free (decoded soleMask) := decode_free (by decide +kernel)

theorem sole_statistics :
    (decoded soleMask).card = 31 ∧ (half ∩ decoded soleMask).card = 21 ∧
    (quarter ∩ decoded soleMask).card = 12 ∧ quarterWord (decoded soleMask) = 3978393 ∧
    ∀ h : Fin 25, quarterWord (decoded soleMask) ≤ rotate25 (quarterWord (decoded soleMask)) h.val := by
  decide +kernel

#print axioms sole_known
#print axioms sole_free
#print axioms sole_statistics
end Erdos142SolePlacement
