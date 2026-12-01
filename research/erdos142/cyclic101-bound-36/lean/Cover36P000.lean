import FiltroOnze101
import Cap36P00G000
import Cap36P00G001
import Cap36P00G002
import Cap36P00G003
import Cap36P00G004
import Cap36P00G005
import Cap36P00G006
import Cap36P00G007
import Cap36P00G008
import Cap36P00G009
import Cap36P00G010
import Cap36P00G011
import Cap36P00G012
import Cap36P00G013
import Cap36P00G014
import Cap36P00G015
import Cap36P00G016
import Cap36P00G017
import Cap36P00G018
import Cap36P00G019
import Cap36P00G020
import Cap36P00G021
import Cap36P00G022
import Cap36P00G023
import Cap36P00G024
import Cap36P00G025
import Cap36P00G026
import Cap36P00G027
import Cap36P00G028
import Cap36P00G029
import Cap36P00G030
import Cap36P00G031
import Cap36P00G032
import Cap36P00G033
import Cap36P00G034
import Cap36P00G035
import Cap36P00G036
import Cap36P00G037
import Cap36P00G038
import Cap36P00G039
import Cap36P00G040
import Cap36P00G041
import Cap36P00G042
import Cap36P00G043
import Cap36P00G044
import Cap36P00G045
import Cap36P00G046
import Cap36P00G047
import Cap36P00G048
import Cap36P00G049
import Cap36P00G050
import Cap36P00G051
import Cap36P00G052
import Cap36P00G053
import Cap36P00G054
import Cap36P00G055
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P0 : Exclusion 36 20 18 0 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P00G000.guard (Exclusion.merge Cap36P00G001.guard Cap36P00G002.guard)) (Exclusion.merge (Exclusion.merge Cap36P00G003.guard Cap36P00G004.guard) (Exclusion.merge Cap36P00G005.guard Cap36P00G006.guard))) (Exclusion.merge (Exclusion.merge Cap36P00G007.guard (Exclusion.merge Cap36P00G008.guard Cap36P00G009.guard)) (Exclusion.merge (Exclusion.merge Cap36P00G010.guard Cap36P00G011.guard) (Exclusion.merge Cap36P00G012.guard Cap36P00G013.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P00G014.guard (Exclusion.merge Cap36P00G015.guard Cap36P00G016.guard)) (Exclusion.merge (Exclusion.merge Cap36P00G017.guard Cap36P00G018.guard) (Exclusion.merge Cap36P00G019.guard Cap36P00G020.guard))) (Exclusion.merge (Exclusion.merge Cap36P00G021.guard (Exclusion.merge Cap36P00G022.guard Cap36P00G023.guard)) (Exclusion.merge (Exclusion.merge Cap36P00G024.guard Cap36P00G025.guard) (Exclusion.merge Cap36P00G026.guard Cap36P00G027.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P00G028.guard (Exclusion.merge Cap36P00G029.guard Cap36P00G030.guard)) (Exclusion.merge (Exclusion.merge Cap36P00G031.guard Cap36P00G032.guard) (Exclusion.merge Cap36P00G033.guard Cap36P00G034.guard))) (Exclusion.merge (Exclusion.merge Cap36P00G035.guard (Exclusion.merge Cap36P00G036.guard Cap36P00G037.guard)) (Exclusion.merge (Exclusion.merge Cap36P00G038.guard Cap36P00G039.guard) (Exclusion.merge Cap36P00G040.guard Cap36P00G041.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P00G042.guard (Exclusion.merge Cap36P00G043.guard Cap36P00G044.guard)) (Exclusion.merge (Exclusion.merge Cap36P00G045.guard Cap36P00G046.guard) (Exclusion.merge Cap36P00G047.guard Cap36P00G048.guard))) (Exclusion.merge (Exclusion.merge Cap36P00G049.guard (Exclusion.merge Cap36P00G050.guard Cap36P00G051.guard)) (Exclusion.merge (Exclusion.merge Cap36P00G052.guard Cap36P00G053.guard) (Exclusion.merge Cap36P00G054.guard Cap36P00G055.guard))))))
theorem covers36P0 : bitmap11 0 &&& guard36P0.mask=bitmap11 0 := by decide +kernel
#print axioms covers36P0
end Erdos142UpperThirtySix
