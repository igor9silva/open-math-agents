import Pagina45R0
import Pagina45R1
import Pagina45R2
import Pagina45R3
import Pagina45R4
import Pagina45R5
import Pagina45R6
import Pagina45R7
import DadosLocais45

namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000

theorem supported : polynomial.fits 17=true := by decide +kernel
theorem valid_runs : ∀ s∈runs,s.1+3*s.2<17 ∧ (s.2:K)≠0 := by decide +kernel
theorem offset_check : polynomial.offset=2491650 := by decide +kernel
theorem local_check (p : Fin 8) : pageTest 14 3 p 22 1702661 runs polynomial=true := by
  fin_cases p
  · exact page0
  · exact page1
  · exact page2
  · exact page3
  · exact page4
  · exact page5
  · exact page6
  · exact page7

#print axioms local_check
end Erdos142PolyCertificate45Data
