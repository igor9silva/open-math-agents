import FiltroOnze101
import Cap35P19G000
import Cap35P19G001
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P19 : Exclusion 35 20 18 19 := (Exclusion.merge Cap35P19G000.guard Cap35P19G001.guard)
theorem covers35P19 : bitmap11 19 &&& guard35P19.mask=bitmap11 19 := by decide +kernel
#print axioms covers35P19
end Erdos142UpperThirtyFive
