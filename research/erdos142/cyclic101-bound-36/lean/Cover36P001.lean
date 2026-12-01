import FiltroOnze101
import Cap36P01G000
import Cap36P01G001
import Cap36P01G002
import Cap36P01G003
import Cap36P01G004
import Cap36P01G005
import Cap36P01G006
import Cap36P01G007
import Cap36P01G008
import Cap36P01G009
import Cap36P01G010
import Cap36P01G011
import Cap36P01G012
import Cap36P01G013
import Cap36P01G014
import Cap36P01G015
import Cap36P01G016
import Cap36P01G017
import Cap36P01G018
import Cap36P01G019
import Cap36P01G020
import Cap36P01G021
import Cap36P01G022
import Cap36P01G023
import Cap36P01G024
import Cap36P01G025
import Cap36P01G026
import Cap36P01G027
import Cap36P01G028
import Cap36P01G029
import Cap36P01G030
import Cap36P01G031
import Cap36P01G032
import Cap36P01G033
import Cap36P01G034
import Cap36P01G035
import Cap36P01G036
import Cap36P01G037
import Cap36P01G038
import Cap36P01G039
import Cap36P01G040
import Cap36P01G041
import Cap36P01G042
import Cap36P01G043
import Cap36P01G044
import Cap36P01G045
import Cap36P01G046
import Cap36P01G047
import Cap36P01G048
import Cap36P01G049
import Cap36P01G050
import Cap36P01G051
import Cap36P01G052
import Cap36P01G053
import Cap36P01G054
import Cap36P01G055
import Cap36P01G056
import Cap36P01G057
import Cap36P01G058
import Cap36P01G059
import Cap36P01G060
import Cap36P01G061
import Cap36P01G062
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P1 : Exclusion 36 20 18 1 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P01G000.guard (Exclusion.merge Cap36P01G001.guard Cap36P01G002.guard)) (Exclusion.merge (Exclusion.merge Cap36P01G003.guard Cap36P01G004.guard) (Exclusion.merge Cap36P01G005.guard Cap36P01G006.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P01G007.guard Cap36P01G008.guard) (Exclusion.merge Cap36P01G009.guard Cap36P01G010.guard)) (Exclusion.merge (Exclusion.merge Cap36P01G011.guard Cap36P01G012.guard) (Exclusion.merge Cap36P01G013.guard Cap36P01G014.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P01G015.guard Cap36P01G016.guard) (Exclusion.merge Cap36P01G017.guard Cap36P01G018.guard)) (Exclusion.merge (Exclusion.merge Cap36P01G019.guard Cap36P01G020.guard) (Exclusion.merge Cap36P01G021.guard Cap36P01G022.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P01G023.guard Cap36P01G024.guard) (Exclusion.merge Cap36P01G025.guard Cap36P01G026.guard)) (Exclusion.merge (Exclusion.merge Cap36P01G027.guard Cap36P01G028.guard) (Exclusion.merge Cap36P01G029.guard Cap36P01G030.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P01G031.guard Cap36P01G032.guard) (Exclusion.merge Cap36P01G033.guard Cap36P01G034.guard)) (Exclusion.merge (Exclusion.merge Cap36P01G035.guard Cap36P01G036.guard) (Exclusion.merge Cap36P01G037.guard Cap36P01G038.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P01G039.guard Cap36P01G040.guard) (Exclusion.merge Cap36P01G041.guard Cap36P01G042.guard)) (Exclusion.merge (Exclusion.merge Cap36P01G043.guard Cap36P01G044.guard) (Exclusion.merge Cap36P01G045.guard Cap36P01G046.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P01G047.guard Cap36P01G048.guard) (Exclusion.merge Cap36P01G049.guard Cap36P01G050.guard)) (Exclusion.merge (Exclusion.merge Cap36P01G051.guard Cap36P01G052.guard) (Exclusion.merge Cap36P01G053.guard Cap36P01G054.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P01G055.guard Cap36P01G056.guard) (Exclusion.merge Cap36P01G057.guard Cap36P01G058.guard)) (Exclusion.merge (Exclusion.merge Cap36P01G059.guard Cap36P01G060.guard) (Exclusion.merge Cap36P01G061.guard Cap36P01G062.guard))))))
theorem covers36P1 : bitmap11 1 &&& guard36P1.mask=bitmap11 1 := by decide +kernel
#print axioms covers36P1
end Erdos142UpperThirtySix
