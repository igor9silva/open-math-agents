import FiltroOnze101
import Cap35P13G000
import Cap35P13G001
import Cap35P13G002
import Cap35P13G003
import Cap35P13G004
import Cap35P13G005
import Cap35P13G006
import Cap35P13G007
import Cap35P13G008
import Cap35P13G009
import Cap35P13G010
import Cap35P13G011
import Cap35P13G012
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P13 : Exclusion 35 20 18 13 := (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P13G000.guard (Exclusion.merge Cap35P13G001.guard Cap35P13G002.guard)) (Exclusion.merge Cap35P13G003.guard (Exclusion.merge Cap35P13G004.guard Cap35P13G005.guard))) (Exclusion.merge (Exclusion.merge Cap35P13G006.guard (Exclusion.merge Cap35P13G007.guard Cap35P13G008.guard)) (Exclusion.merge (Exclusion.merge Cap35P13G009.guard Cap35P13G010.guard) (Exclusion.merge Cap35P13G011.guard Cap35P13G012.guard))))
theorem covers35P13 : bitmap11 13 &&& guard35P13.mask=bitmap11 13 := by decide +kernel
#print axioms covers35P13
end Erdos142UpperThirtyFive
