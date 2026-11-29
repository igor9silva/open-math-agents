import Quarto45P4Q0
import Quarto45P4Q1
import Quarto45P4Q2
import Quarto45P4Q3
namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem page4 : pageTest 14 3 4 22 1702661 runs polynomial=true := by
  change pageTest 14 3 4 22 1702661 runs (.plus (.plus polynomial.firstChild.firstChild polynomial.firstChild.secondChild) (.plus polynomial.secondChild.firstChild polynomial.secondChild.secondChild))=true
  rw [page_four,holdsp4q0,holdsp4q1,holdsp4q2,holdsp4q3]
  decide +kernel
#print axioms page4
end Erdos142PolyCertificate45Data
