import Quarto45P2Q0
import Quarto45P2Q1
import Quarto45P2Q2
import Quarto45P2Q3
namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem page2 : pageTest 14 3 2 22 1702661 runs polynomial=true := by
  change pageTest 14 3 2 22 1702661 runs (.plus (.plus polynomial.firstChild.firstChild polynomial.firstChild.secondChild) (.plus polynomial.secondChild.firstChild polynomial.secondChild.secondChild))=true
  rw [page_four,holdsp2q0,holdsp2q1,holdsp2q2,holdsp2q3]
  decide +kernel
#print axioms page2
end Erdos142PolyCertificate45Data
