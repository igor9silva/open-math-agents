import FiltroOnze101
import Cap36P25G000
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P25 : Exclusion 36 20 18 25 := Cap36P25G000.guard
theorem covers36P25 : bitmap11 25 &&& guard36P25.mask=bitmap11 25 := by decide +kernel
#print axioms covers36P25
end Erdos142UpperThirtySix
