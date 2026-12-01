import FiltroOnze101
import Cap35P20G000
import Cap35P20G001
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P20 : Exclusion 35 20 18 20 := (Exclusion.merge Cap35P20G000.guard Cap35P20G001.guard)
theorem covers35P20 : bitmap11 20 &&& guard35P20.mask=bitmap11 20 := by decide +kernel
#print axioms covers35P20
end Erdos142UpperThirtyFive
