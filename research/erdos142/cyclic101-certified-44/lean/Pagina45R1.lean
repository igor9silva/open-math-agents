import Quarto45P1Q0
import Quarto45P1Q1
import Quarto45P1Q2
import Quarto45P1Q3
namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem page1 : pageTest 14 3 1 22 1702661 runs polynomial=true := by
  change pageTest 14 3 1 22 1702661 runs (.plus (.plus polynomial.firstChild.firstChild polynomial.firstChild.secondChild) (.plus polynomial.secondChild.firstChild polynomial.secondChild.secondChild))=true
  rw [page_four,holdsp1q0,holdsp1q1,holdsp1q2,holdsp1q3]
  decide +kernel
#print axioms page1
end Erdos142PolyCertificate45Data
