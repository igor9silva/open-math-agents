import FiltroOnze101
import Cap35P12G000
import Cap35P12G001
import Cap35P12G002
import Cap35P12G003
import Cap35P12G004
import Cap35P12G005
import Cap35P12G006
import Cap35P12G007
import Cap35P12G008
import Cap35P12G009
import Cap35P12G010
import Cap35P12G011
import Cap35P12G012
import Cap35P12G013
import Cap35P12G014
import Cap35P12G015
import Cap35P12G016
import Cap35P12G017
import Cap35P12G018
import Cap35P12G019
import Cap35P12G020
import Cap35P12G021
import Cap35P12G022
import Cap35P12G023
import Cap35P12G024
import Cap35P12G025
import Cap35P12G026
import Cap35P12G027
import Cap35P12G028
import Cap35P12G029
import Cap35P12G030
import Cap35P12G031
import Cap35P12G032
import Cap35P12G033
import Cap35P12G034
import Cap35P12G035
import Cap35P12G036
import Cap35P12G037
import Cap35P12G038
import Cap35P12G039
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P12 : Exclusion 35 20 18 12 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P12G000.guard Cap35P12G001.guard) (Exclusion.merge Cap35P12G002.guard (Exclusion.merge Cap35P12G003.guard Cap35P12G004.guard))) (Exclusion.merge (Exclusion.merge Cap35P12G005.guard Cap35P12G006.guard) (Exclusion.merge Cap35P12G007.guard (Exclusion.merge Cap35P12G008.guard Cap35P12G009.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P12G010.guard Cap35P12G011.guard) (Exclusion.merge Cap35P12G012.guard (Exclusion.merge Cap35P12G013.guard Cap35P12G014.guard))) (Exclusion.merge (Exclusion.merge Cap35P12G015.guard Cap35P12G016.guard) (Exclusion.merge Cap35P12G017.guard (Exclusion.merge Cap35P12G018.guard Cap35P12G019.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P12G020.guard Cap35P12G021.guard) (Exclusion.merge Cap35P12G022.guard (Exclusion.merge Cap35P12G023.guard Cap35P12G024.guard))) (Exclusion.merge (Exclusion.merge Cap35P12G025.guard Cap35P12G026.guard) (Exclusion.merge Cap35P12G027.guard (Exclusion.merge Cap35P12G028.guard Cap35P12G029.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P12G030.guard Cap35P12G031.guard) (Exclusion.merge Cap35P12G032.guard (Exclusion.merge Cap35P12G033.guard Cap35P12G034.guard))) (Exclusion.merge (Exclusion.merge Cap35P12G035.guard Cap35P12G036.guard) (Exclusion.merge Cap35P12G037.guard (Exclusion.merge Cap35P12G038.guard Cap35P12G039.guard))))))
theorem covers35P12 : bitmap11 12 &&& guard35P12.mask=bitmap11 12 := by decide +kernel
#print axioms covers35P12
end Erdos142UpperThirtyFive
