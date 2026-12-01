import FiltroOnze101
import Cap35P10G000
import Cap35P10G001
import Cap35P10G002
import Cap35P10G003
import Cap35P10G004
import Cap35P10G005
import Cap35P10G006
import Cap35P10G007
import Cap35P10G008
import Cap35P10G009
import Cap35P10G010
import Cap35P10G011
import Cap35P10G012
import Cap35P10G013
import Cap35P10G014
import Cap35P10G015
import Cap35P10G016
import Cap35P10G017
import Cap35P10G018
import Cap35P10G019
import Cap35P10G020
import Cap35P10G021
import Cap35P10G022
import Cap35P10G023
import Cap35P10G024
import Cap35P10G025
import Cap35P10G026
import Cap35P10G027
import Cap35P10G028
import Cap35P10G029
import Cap35P10G030
import Cap35P10G031
import Cap35P10G032
import Cap35P10G033
import Cap35P10G034
import Cap35P10G035
import Cap35P10G036
import Cap35P10G037
import Cap35P10G038
import Cap35P10G039
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P10 : Exclusion 35 20 18 10 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P10G000.guard Cap35P10G001.guard) (Exclusion.merge Cap35P10G002.guard (Exclusion.merge Cap35P10G003.guard Cap35P10G004.guard))) (Exclusion.merge (Exclusion.merge Cap35P10G005.guard Cap35P10G006.guard) (Exclusion.merge Cap35P10G007.guard (Exclusion.merge Cap35P10G008.guard Cap35P10G009.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P10G010.guard Cap35P10G011.guard) (Exclusion.merge Cap35P10G012.guard (Exclusion.merge Cap35P10G013.guard Cap35P10G014.guard))) (Exclusion.merge (Exclusion.merge Cap35P10G015.guard Cap35P10G016.guard) (Exclusion.merge Cap35P10G017.guard (Exclusion.merge Cap35P10G018.guard Cap35P10G019.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P10G020.guard Cap35P10G021.guard) (Exclusion.merge Cap35P10G022.guard (Exclusion.merge Cap35P10G023.guard Cap35P10G024.guard))) (Exclusion.merge (Exclusion.merge Cap35P10G025.guard Cap35P10G026.guard) (Exclusion.merge Cap35P10G027.guard (Exclusion.merge Cap35P10G028.guard Cap35P10G029.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P10G030.guard Cap35P10G031.guard) (Exclusion.merge Cap35P10G032.guard (Exclusion.merge Cap35P10G033.guard Cap35P10G034.guard))) (Exclusion.merge (Exclusion.merge Cap35P10G035.guard Cap35P10G036.guard) (Exclusion.merge Cap35P10G037.guard (Exclusion.merge Cap35P10G038.guard Cap35P10G039.guard))))))
theorem covers35P10 : bitmap11 10 &&& guard35P10.mask=bitmap11 10 := by decide +kernel
#print axioms covers35P10
end Erdos142UpperThirtyFive
