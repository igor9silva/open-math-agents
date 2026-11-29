import Quarto45P0Q0
import Quarto45P0Q1
import Quarto45P0Q2
import Quarto45P0Q3
namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem page0 : pageTest 14 3 0 22 1702661 runs polynomial=true := by
  change pageTest 14 3 0 22 1702661 runs (.plus (.plus polynomial.firstChild.firstChild polynomial.firstChild.secondChild) (.plus polynomial.secondChild.firstChild polynomial.secondChild.secondChild))=true
  rw [page_four,holdsp0q0,holdsp0q1,holdsp0q2,holdsp0q3]
  decide +kernel
#print axioms page0
end Erdos142PolyCertificate45Data
