import FiltroOnze101
import Cap35P09G000
import Cap35P09G001
import Cap35P09G002
import Cap35P09G003
import Cap35P09G004
import Cap35P09G005
import Cap35P09G006
import Cap35P09G007
import Cap35P09G008
import Cap35P09G009
import Cap35P09G010
import Cap35P09G011
import Cap35P09G012
import Cap35P09G013
import Cap35P09G014
import Cap35P09G015
import Cap35P09G016
import Cap35P09G017
import Cap35P09G018
import Cap35P09G019
import Cap35P09G020
import Cap35P09G021
import Cap35P09G022
import Cap35P09G023
import Cap35P09G024
import Cap35P09G025
import Cap35P09G026
import Cap35P09G027
import Cap35P09G028
import Cap35P09G029
import Cap35P09G030
import Cap35P09G031
import Cap35P09G032
import Cap35P09G033
import Cap35P09G034
import Cap35P09G035
import Cap35P09G036
import Cap35P09G037
import Cap35P09G038
import Cap35P09G039
import Cap35P09G040
import Cap35P09G041
import Cap35P09G042
import Cap35P09G043
import Cap35P09G044
import Cap35P09G045
import Cap35P09G046
import Cap35P09G047
import Cap35P09G048
import Cap35P09G049
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P9 : Exclusion 35 20 18 9 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P09G000.guard (Exclusion.merge Cap35P09G001.guard Cap35P09G002.guard)) (Exclusion.merge Cap35P09G003.guard (Exclusion.merge Cap35P09G004.guard Cap35P09G005.guard))) (Exclusion.merge (Exclusion.merge Cap35P09G006.guard (Exclusion.merge Cap35P09G007.guard Cap35P09G008.guard)) (Exclusion.merge Cap35P09G009.guard (Exclusion.merge Cap35P09G010.guard Cap35P09G011.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P09G012.guard (Exclusion.merge Cap35P09G013.guard Cap35P09G014.guard)) (Exclusion.merge Cap35P09G015.guard (Exclusion.merge Cap35P09G016.guard Cap35P09G017.guard))) (Exclusion.merge (Exclusion.merge Cap35P09G018.guard (Exclusion.merge Cap35P09G019.guard Cap35P09G020.guard)) (Exclusion.merge (Exclusion.merge Cap35P09G021.guard Cap35P09G022.guard) (Exclusion.merge Cap35P09G023.guard Cap35P09G024.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P09G025.guard (Exclusion.merge Cap35P09G026.guard Cap35P09G027.guard)) (Exclusion.merge Cap35P09G028.guard (Exclusion.merge Cap35P09G029.guard Cap35P09G030.guard))) (Exclusion.merge (Exclusion.merge Cap35P09G031.guard (Exclusion.merge Cap35P09G032.guard Cap35P09G033.guard)) (Exclusion.merge Cap35P09G034.guard (Exclusion.merge Cap35P09G035.guard Cap35P09G036.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P09G037.guard (Exclusion.merge Cap35P09G038.guard Cap35P09G039.guard)) (Exclusion.merge Cap35P09G040.guard (Exclusion.merge Cap35P09G041.guard Cap35P09G042.guard))) (Exclusion.merge (Exclusion.merge Cap35P09G043.guard (Exclusion.merge Cap35P09G044.guard Cap35P09G045.guard)) (Exclusion.merge (Exclusion.merge Cap35P09G046.guard Cap35P09G047.guard) (Exclusion.merge Cap35P09G048.guard Cap35P09G049.guard))))))
theorem covers35P9 : bitmap11 9 &&& guard35P9.mask=bitmap11 9 := by decide +kernel
#print axioms covers35P9
end Erdos142UpperThirtyFive
