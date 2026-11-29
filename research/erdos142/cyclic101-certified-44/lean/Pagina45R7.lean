import Quarto45P7Q0
import Quarto45P7Q1
import Quarto45P7Q2
import Quarto45P7Q3
namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000
theorem page7 : pageTest 14 3 7 22 1702661 runs polynomial=true := by
  change pageTest 14 3 7 22 1702661 runs (.plus (.plus polynomial.firstChild.firstChild polynomial.firstChild.secondChild) (.plus polynomial.secondChild.firstChild polynomial.secondChild.secondChild))=true
  rw [page_four,holdsp7q0,holdsp7q1,holdsp7q2,holdsp7q3]
  decide +kernel
#print axioms page7
end Erdos142PolyCertificate45Data
