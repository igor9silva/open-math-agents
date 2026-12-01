import FiltroOnze101
import Cap36P05G000
import Cap36P05G001
import Cap36P05G002
import Cap36P05G003
import Cap36P05G004
import Cap36P05G005
import Cap36P05G006
import Cap36P05G007
import Cap36P05G008
import Cap36P05G009
import Cap36P05G010
import Cap36P05G011
import Cap36P05G012
import Cap36P05G013
import Cap36P05G014
import Cap36P05G015
import Cap36P05G016
import Cap36P05G017
import Cap36P05G018
import Cap36P05G019
import Cap36P05G020
import Cap36P05G021
import Cap36P05G022
import Cap36P05G023
import Cap36P05G024
import Cap36P05G025
import Cap36P05G026
import Cap36P05G027
import Cap36P05G028
import Cap36P05G029
import Cap36P05G030
import Cap36P05G031
import Cap36P05G032
import Cap36P05G033
import Cap36P05G034
import Cap36P05G035
import Cap36P05G036
import Cap36P05G037
import Cap36P05G038
import Cap36P05G039
import Cap36P05G040
import Cap36P05G041
import Cap36P05G042
import Cap36P05G043
import Cap36P05G044
import Cap36P05G045
import Cap36P05G046
import Cap36P05G047
import Cap36P05G048
import Cap36P05G049
import Cap36P05G050
import Cap36P05G051
import Cap36P05G052
import Cap36P05G053
import Cap36P05G054
import Cap36P05G055
import Cap36P05G056
import Cap36P05G057
import Cap36P05G058
import Cap36P05G059
import Cap36P05G060
import Cap36P05G061
import Cap36P05G062
import Cap36P05G063
import Cap36P05G064
import Cap36P05G065
import Cap36P05G066
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P5 : Exclusion 36 20 18 5 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P05G000.guard Cap36P05G001.guard) (Exclusion.merge Cap36P05G002.guard Cap36P05G003.guard)) (Exclusion.merge (Exclusion.merge Cap36P05G004.guard Cap36P05G005.guard) (Exclusion.merge Cap36P05G006.guard Cap36P05G007.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P05G008.guard Cap36P05G009.guard) (Exclusion.merge Cap36P05G010.guard Cap36P05G011.guard)) (Exclusion.merge (Exclusion.merge Cap36P05G012.guard Cap36P05G013.guard) (Exclusion.merge Cap36P05G014.guard Cap36P05G015.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P05G016.guard Cap36P05G017.guard) (Exclusion.merge Cap36P05G018.guard Cap36P05G019.guard)) (Exclusion.merge (Exclusion.merge Cap36P05G020.guard Cap36P05G021.guard) (Exclusion.merge Cap36P05G022.guard Cap36P05G023.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P05G024.guard Cap36P05G025.guard) (Exclusion.merge Cap36P05G026.guard Cap36P05G027.guard)) (Exclusion.merge (Exclusion.merge Cap36P05G028.guard Cap36P05G029.guard) (Exclusion.merge Cap36P05G030.guard (Exclusion.merge Cap36P05G031.guard Cap36P05G032.guard)))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P05G033.guard Cap36P05G034.guard) (Exclusion.merge Cap36P05G035.guard Cap36P05G036.guard)) (Exclusion.merge (Exclusion.merge Cap36P05G037.guard Cap36P05G038.guard) (Exclusion.merge Cap36P05G039.guard Cap36P05G040.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P05G041.guard Cap36P05G042.guard) (Exclusion.merge Cap36P05G043.guard Cap36P05G044.guard)) (Exclusion.merge (Exclusion.merge Cap36P05G045.guard Cap36P05G046.guard) (Exclusion.merge Cap36P05G047.guard (Exclusion.merge Cap36P05G048.guard Cap36P05G049.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P05G050.guard Cap36P05G051.guard) (Exclusion.merge Cap36P05G052.guard Cap36P05G053.guard)) (Exclusion.merge (Exclusion.merge Cap36P05G054.guard Cap36P05G055.guard) (Exclusion.merge Cap36P05G056.guard Cap36P05G057.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P05G058.guard Cap36P05G059.guard) (Exclusion.merge Cap36P05G060.guard Cap36P05G061.guard)) (Exclusion.merge (Exclusion.merge Cap36P05G062.guard Cap36P05G063.guard) (Exclusion.merge Cap36P05G064.guard (Exclusion.merge Cap36P05G065.guard Cap36P05G066.guard)))))))
theorem covers36P5 : bitmap11 5 &&& guard36P5.mask=bitmap11 5 := by decide +kernel
#print axioms covers36P5
end Erdos142UpperThirtySix
