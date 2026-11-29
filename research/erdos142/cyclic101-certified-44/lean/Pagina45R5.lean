import Quarto45P5Q0
import Quarto45P5Q1
import Quarto45P5Q2
import Quarto45P5Q3
namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem page5 : pageTest 14 3 5 22 1702661 runs polynomial=true := by
  change pageTest 14 3 5 22 1702661 runs (.plus (.plus polynomial.firstChild.firstChild polynomial.firstChild.secondChild) (.plus polynomial.secondChild.firstChild polynomial.secondChild.secondChild))=true
  rw [page_four,holdsp5q0,holdsp5q1,holdsp5q2,holdsp5q3]
  decide +kernel
#print axioms page5
end Erdos142PolyCertificate45Data
