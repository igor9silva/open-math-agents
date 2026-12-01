import FiltroOnze101
import Cap35P14G000
import Cap35P14G001
import Cap35P14G002
import Cap35P14G003
import Cap35P14G004
import Cap35P14G005
import Cap35P14G006
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P14 : Exclusion 35 20 18 14 := (Exclusion.merge (Exclusion.merge Cap35P14G000.guard (Exclusion.merge Cap35P14G001.guard Cap35P14G002.guard)) (Exclusion.merge (Exclusion.merge Cap35P14G003.guard Cap35P14G004.guard) (Exclusion.merge Cap35P14G005.guard Cap35P14G006.guard)))
theorem covers35P14 : bitmap11 14 &&& guard35P14.mask=bitmap11 14 := by decide +kernel
#print axioms covers35P14
end Erdos142UpperThirtyFive
