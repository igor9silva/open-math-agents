import FiltroOnze101
import Cap36P21G000
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P21 : Exclusion 36 20 18 21 := Cap36P21G000.guard
theorem covers36P21 : bitmap11 21 &&& guard36P21.mask=bitmap11 21 := by decide +kernel
#print axioms covers36P21
end Erdos142UpperThirtySix
