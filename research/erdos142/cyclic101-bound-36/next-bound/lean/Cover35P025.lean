import FiltroOnze101
import Cap35P25G000
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P25 : Exclusion 35 20 18 25 := Cap35P25G000.guard
theorem covers35P25 : bitmap11 25 &&& guard35P25.mask=bitmap11 25 := by decide +kernel
#print axioms covers35P25
end Erdos142UpperThirtyFive
