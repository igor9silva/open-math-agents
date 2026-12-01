import FiltroOnze101
import Cap36P19G000
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P19 : Exclusion 36 20 18 19 := Cap36P19G000.guard
theorem covers36P19 : bitmap11 19 &&& guard36P19.mask=bitmap11 19 := by decide +kernel
#print axioms covers36P19
end Erdos142UpperThirtySix
