import FiltroOnze101
import Cap35P21G000
import Cap35P21G001
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P21 : Exclusion 35 20 18 21 := (Exclusion.merge Cap35P21G000.guard Cap35P21G001.guard)
theorem covers35P21 : bitmap11 21 &&& guard35P21.mask=bitmap11 21 := by decide +kernel
#print axioms covers35P21
end Erdos142UpperThirtyFive
