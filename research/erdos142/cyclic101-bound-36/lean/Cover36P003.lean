import FiltroOnze101
import Cap36P03G000
import Cap36P03G001
import Cap36P03G002
import Cap36P03G003
import Cap36P03G004
import Cap36P03G005
import Cap36P03G006
import Cap36P03G007
import Cap36P03G008
import Cap36P03G009
import Cap36P03G010
import Cap36P03G011
import Cap36P03G012
import Cap36P03G013
import Cap36P03G014
import Cap36P03G015
import Cap36P03G016
import Cap36P03G017
import Cap36P03G018
import Cap36P03G019
import Cap36P03G020
import Cap36P03G021
import Cap36P03G022
import Cap36P03G023
import Cap36P03G024
import Cap36P03G025
import Cap36P03G026
import Cap36P03G027
import Cap36P03G028
import Cap36P03G029
import Cap36P03G030
import Cap36P03G031
import Cap36P03G032
import Cap36P03G033
import Cap36P03G034
import Cap36P03G035
import Cap36P03G036
import Cap36P03G037
import Cap36P03G038
import Cap36P03G039
import Cap36P03G040
import Cap36P03G041
import Cap36P03G042
import Cap36P03G043
import Cap36P03G044
import Cap36P03G045
import Cap36P03G046
import Cap36P03G047
import Cap36P03G048
import Cap36P03G049
import Cap36P03G050
import Cap36P03G051
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P3 : Exclusion 36 20 18 3 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P03G000.guard (Exclusion.merge Cap36P03G001.guard Cap36P03G002.guard)) (Exclusion.merge Cap36P03G003.guard (Exclusion.merge Cap36P03G004.guard Cap36P03G005.guard))) (Exclusion.merge (Exclusion.merge Cap36P03G006.guard (Exclusion.merge Cap36P03G007.guard Cap36P03G008.guard)) (Exclusion.merge (Exclusion.merge Cap36P03G009.guard Cap36P03G010.guard) (Exclusion.merge Cap36P03G011.guard Cap36P03G012.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P03G013.guard (Exclusion.merge Cap36P03G014.guard Cap36P03G015.guard)) (Exclusion.merge Cap36P03G016.guard (Exclusion.merge Cap36P03G017.guard Cap36P03G018.guard))) (Exclusion.merge (Exclusion.merge Cap36P03G019.guard (Exclusion.merge Cap36P03G020.guard Cap36P03G021.guard)) (Exclusion.merge (Exclusion.merge Cap36P03G022.guard Cap36P03G023.guard) (Exclusion.merge Cap36P03G024.guard Cap36P03G025.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P03G026.guard (Exclusion.merge Cap36P03G027.guard Cap36P03G028.guard)) (Exclusion.merge Cap36P03G029.guard (Exclusion.merge Cap36P03G030.guard Cap36P03G031.guard))) (Exclusion.merge (Exclusion.merge Cap36P03G032.guard (Exclusion.merge Cap36P03G033.guard Cap36P03G034.guard)) (Exclusion.merge (Exclusion.merge Cap36P03G035.guard Cap36P03G036.guard) (Exclusion.merge Cap36P03G037.guard Cap36P03G038.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P03G039.guard (Exclusion.merge Cap36P03G040.guard Cap36P03G041.guard)) (Exclusion.merge Cap36P03G042.guard (Exclusion.merge Cap36P03G043.guard Cap36P03G044.guard))) (Exclusion.merge (Exclusion.merge Cap36P03G045.guard (Exclusion.merge Cap36P03G046.guard Cap36P03G047.guard)) (Exclusion.merge (Exclusion.merge Cap36P03G048.guard Cap36P03G049.guard) (Exclusion.merge Cap36P03G050.guard Cap36P03G051.guard))))))
theorem covers36P3 : bitmap11 3 &&& guard36P3.mask=bitmap11 3 := by decide +kernel
#print axioms covers36P3
end Erdos142UpperThirtySix
