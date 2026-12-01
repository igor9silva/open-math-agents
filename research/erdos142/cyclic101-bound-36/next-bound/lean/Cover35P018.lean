import FiltroOnze101
import Cap35P18G000
import Cap35P18G001
import Cap35P18G002
import Cap35P18G003
import Cap35P18G004
import Cap35P18G005
import Cap35P18G006
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P18 : Exclusion 35 20 18 18 := (Exclusion.merge (Exclusion.merge Cap35P18G000.guard (Exclusion.merge Cap35P18G001.guard Cap35P18G002.guard)) (Exclusion.merge (Exclusion.merge Cap35P18G003.guard Cap35P18G004.guard) (Exclusion.merge Cap35P18G005.guard Cap35P18G006.guard)))
theorem covers35P18 : bitmap11 18 &&& guard35P18.mask=bitmap11 18 := by decide +kernel
#print axioms covers35P18
end Erdos142UpperThirtyFive
