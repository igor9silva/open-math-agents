import DadosLocais45
import ArvoreDaMedia
namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial
set_option maxRecDepth 35000
set_option maxHeartbeats 20000000
theorem checkR100 : (polynomial.secondChild.firstChild.firstChild).valid rep 228=true := by decide +kernel
#print axioms checkR100
end Erdos142PolyCertificate45Data
