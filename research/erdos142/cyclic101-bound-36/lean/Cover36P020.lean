import FiltroOnze101
import Cap36P20G000
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P20 : Exclusion 36 20 18 20 := Cap36P20G000.guard
theorem covers36P20 : bitmap11 20 &&& guard36P20.mask=bitmap11 20 := by decide +kernel
#print axioms covers36P20
end Erdos142UpperThirtySix
