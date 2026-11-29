import DadosLocais46
import ArvoreDaMedia
namespace Erdos142PolyCertificate46Data
open Erdos142Polynomial
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000
theorem checkedNear : (polynomial.secondChild.firstChild).valid rep 159=true := by decide +kernel
#print axioms checkedNear
end Erdos142PolyCertificate46Data
