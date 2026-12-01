import AfterFourQuarticPages101
import Split101Page15
import Split101Page19
import Split101Page20
import Split101Page21

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000

namespace Erdos142FourPages
open Finset Erdos142Reduction Erdos142AffineNormal Erdos142ClassifiedForest
open Erdos142QuarterAtlas Erdos142SolePlacement Erdos142SquareExamples

def checkedFour : Four :=
  ⟨Split101Page15.checked,Split101Page19.checked,Split101Page20.checked,Split101Page21.checked,
   Split101Page15.covered,Split101Page19.covered,Split101Page20.covered,Split101Page21.covered⟩

theorem four_pages_exact (A : Finset G) : qualifies A ↔ A = decoded soleMask :=
  unique_if_filled checkedFour A

theorem remaining_sixteen (rest : Register 30 17)
    (fills : ∀ p : Fin 128, p.val ∈ remainingSixteen →
      required9 p.val &&& rest.masks[p.val] = required9 p.val) : NormalClassification :=
  reduction checkedFour rest fills

#print axioms four_pages_exact
#print axioms remaining_sixteen
end Erdos142FourPages
