import FiltroOnze101
import Cap36P08G000
import Cap36P08G001
import Cap36P08G002
import Cap36P08G003
import Cap36P08G004
import Cap36P08G005
import Cap36P08G006
import Cap36P08G007
import Cap36P08G008
import Cap36P08G009
import Cap36P08G010
import Cap36P08G011
import Cap36P08G012
import Cap36P08G013
import Cap36P08G014
import Cap36P08G015
import Cap36P08G016
import Cap36P08G017
import Cap36P08G018
import Cap36P08G019
import Cap36P08G020
import Cap36P08G021
import Cap36P08G022
import Cap36P08G023
import Cap36P08G024
import Cap36P08G025
import Cap36P08G026
import Cap36P08G027
import Cap36P08G028
import Cap36P08G029
import Cap36P08G030
import Cap36P08G031
import Cap36P08G032
import Cap36P08G033
import Cap36P08G034
import Cap36P08G035
import Cap36P08G036
import Cap36P08G037
import Cap36P08G038
import Cap36P08G039
import Cap36P08G040
import Cap36P08G041
import Cap36P08G042
import Cap36P08G043
import Cap36P08G044
import Cap36P08G045
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P8 : Exclusion 36 20 18 8 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P08G000.guard Cap36P08G001.guard) (Exclusion.merge Cap36P08G002.guard (Exclusion.merge Cap36P08G003.guard Cap36P08G004.guard))) (Exclusion.merge (Exclusion.merge Cap36P08G005.guard (Exclusion.merge Cap36P08G006.guard Cap36P08G007.guard)) (Exclusion.merge Cap36P08G008.guard (Exclusion.merge Cap36P08G009.guard Cap36P08G010.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P08G011.guard (Exclusion.merge Cap36P08G012.guard Cap36P08G013.guard)) (Exclusion.merge Cap36P08G014.guard (Exclusion.merge Cap36P08G015.guard Cap36P08G016.guard))) (Exclusion.merge (Exclusion.merge Cap36P08G017.guard (Exclusion.merge Cap36P08G018.guard Cap36P08G019.guard)) (Exclusion.merge Cap36P08G020.guard (Exclusion.merge Cap36P08G021.guard Cap36P08G022.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P08G023.guard Cap36P08G024.guard) (Exclusion.merge Cap36P08G025.guard (Exclusion.merge Cap36P08G026.guard Cap36P08G027.guard))) (Exclusion.merge (Exclusion.merge Cap36P08G028.guard (Exclusion.merge Cap36P08G029.guard Cap36P08G030.guard)) (Exclusion.merge Cap36P08G031.guard (Exclusion.merge Cap36P08G032.guard Cap36P08G033.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P08G034.guard (Exclusion.merge Cap36P08G035.guard Cap36P08G036.guard)) (Exclusion.merge Cap36P08G037.guard (Exclusion.merge Cap36P08G038.guard Cap36P08G039.guard))) (Exclusion.merge (Exclusion.merge Cap36P08G040.guard (Exclusion.merge Cap36P08G041.guard Cap36P08G042.guard)) (Exclusion.merge Cap36P08G043.guard (Exclusion.merge Cap36P08G044.guard Cap36P08G045.guard))))))
theorem covers36P8 : bitmap11 8 &&& guard36P8.mask=bitmap11 8 := by decide +kernel
#print axioms covers36P8
end Erdos142UpperThirtySix
