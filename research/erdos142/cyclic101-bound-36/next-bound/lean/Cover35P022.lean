import FiltroOnze101
import Cap35P22G000
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P22 : Exclusion 35 20 18 22 := Cap35P22G000.guard
theorem covers35P22 : bitmap11 22 &&& guard35P22.mask=bitmap11 22 := by decide +kernel
#print axioms covers35P22
end Erdos142UpperThirtyFive
