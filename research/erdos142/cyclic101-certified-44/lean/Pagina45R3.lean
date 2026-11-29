import Quarto45P3Q0
import Quarto45P3Q1
import Quarto45P3Q2
import Quarto45P3Q3
namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem page3 : pageTest 14 3 3 22 1702661 runs polynomial=true := by
  change pageTest 14 3 3 22 1702661 runs (.plus (.plus polynomial.firstChild.firstChild polynomial.firstChild.secondChild) (.plus polynomial.secondChild.firstChild polynomial.secondChild.secondChild))=true
  rw [page_four,holdsp3q0,holdsp3q1,holdsp3q2,holdsp3q3]
  decide +kernel
#print axioms page3
end Erdos142PolyCertificate45Data
