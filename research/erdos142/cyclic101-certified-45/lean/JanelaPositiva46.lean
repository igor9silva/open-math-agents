import DadosLocais46

namespace Erdos142PolyCertificate46Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000

theorem supported : polynomial.fits 15=true := by decide +kernel
theorem valid_runs : ∀ s∈runs,s.1+3*s.2<15 ∧ (s.2:K)≠0 := by decide +kernel
theorem offset_check : polynomial.offset=2221851 := by decide +kernel
theorem local_check : test 15 22 1972527 runs polynomial=true := by decide +kernel
#print axioms local_check
end Erdos142PolyCertificate46Data
