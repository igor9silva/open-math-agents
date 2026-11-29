import Quarto45P6Q0
import Quarto45P6Q1
import Quarto45P6Q2
import Quarto45P6Q3
namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem page6 : pageTest 14 3 6 22 1702661 runs polynomial=true := by
  change pageTest 14 3 6 22 1702661 runs (.plus (.plus polynomial.firstChild.firstChild polynomial.firstChild.secondChild) (.plus polynomial.secondChild.firstChild polynomial.secondChild.secondChild))=true
  rw [page_four,holdsp6q0,holdsp6q1,holdsp6q2,holdsp6q3]
  decide +kernel
#print axioms page6
end Erdos142PolyCertificate45Data
