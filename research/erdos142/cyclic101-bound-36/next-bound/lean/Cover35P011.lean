import FiltroOnze101
import Cap35P11G000
import Cap35P11G001
import Cap35P11G002
import Cap35P11G003
import Cap35P11G004
import Cap35P11G005
import Cap35P11G006
import Cap35P11G007
import Cap35P11G008
import Cap35P11G009
import Cap35P11G010
import Cap35P11G011
import Cap35P11G012
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P11 : Exclusion 35 20 18 11 := (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P11G000.guard (Exclusion.merge Cap35P11G001.guard Cap35P11G002.guard)) (Exclusion.merge Cap35P11G003.guard (Exclusion.merge Cap35P11G004.guard Cap35P11G005.guard))) (Exclusion.merge (Exclusion.merge Cap35P11G006.guard (Exclusion.merge Cap35P11G007.guard Cap35P11G008.guard)) (Exclusion.merge (Exclusion.merge Cap35P11G009.guard Cap35P11G010.guard) (Exclusion.merge Cap35P11G011.guard Cap35P11G012.guard))))
theorem covers35P11 : bitmap11 11 &&& guard35P11.mask=bitmap11 11 := by decide +kernel
#print axioms covers35P11
end Erdos142UpperThirtyFive
