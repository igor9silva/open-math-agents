import FiltroOnze101
import Cap36P22G000
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P22 : Exclusion 36 20 18 22 := Cap36P22G000.guard
theorem covers36P22 : bitmap11 22 &&& guard36P22.mask=bitmap11 22 := by decide +kernel
#print axioms covers36P22
end Erdos142UpperThirtySix
