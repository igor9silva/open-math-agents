import FiltroOnze101
import Cap35P15G000
import Cap35P15G001
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P15 : Exclusion 35 20 18 15 := (Exclusion.merge Cap35P15G000.guard Cap35P15G001.guard)
theorem covers35P15 : bitmap11 15 &&& guard35P15.mask=bitmap11 15 := by decide +kernel
#print axioms covers35P15
end Erdos142UpperThirtyFive
