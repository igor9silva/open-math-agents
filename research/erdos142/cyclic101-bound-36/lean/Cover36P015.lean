import FiltroOnze101
import Cap36P15G000
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P15 : Exclusion 36 20 18 15 := Cap36P15G000.guard
theorem covers36P15 : bitmap11 15 &&& guard36P15.mask=bitmap11 15 := by decide +kernel
#print axioms covers36P15
end Erdos142UpperThirtySix
