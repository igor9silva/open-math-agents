import FiltroOnze101
import Cap36P10G000
import Cap36P10G001
import Cap36P10G002
import Cap36P10G003
import Cap36P10G004
import Cap36P10G005
import Cap36P10G006
import Cap36P10G007
import Cap36P10G008
import Cap36P10G009
import Cap36P10G010
import Cap36P10G011
import Cap36P10G012
import Cap36P10G013
import Cap36P10G014
import Cap36P10G015
import Cap36P10G016
import Cap36P10G017
import Cap36P10G018
import Cap36P10G019
import Cap36P10G020
import Cap36P10G021
import Cap36P10G022
import Cap36P10G023
import Cap36P10G024
import Cap36P10G025
import Cap36P10G026
import Cap36P10G027
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P10 : Exclusion 36 20 18 10 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P10G000.guard (Exclusion.merge Cap36P10G001.guard Cap36P10G002.guard)) (Exclusion.merge (Exclusion.merge Cap36P10G003.guard Cap36P10G004.guard) (Exclusion.merge Cap36P10G005.guard Cap36P10G006.guard))) (Exclusion.merge (Exclusion.merge Cap36P10G007.guard (Exclusion.merge Cap36P10G008.guard Cap36P10G009.guard)) (Exclusion.merge (Exclusion.merge Cap36P10G010.guard Cap36P10G011.guard) (Exclusion.merge Cap36P10G012.guard Cap36P10G013.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P10G014.guard (Exclusion.merge Cap36P10G015.guard Cap36P10G016.guard)) (Exclusion.merge (Exclusion.merge Cap36P10G017.guard Cap36P10G018.guard) (Exclusion.merge Cap36P10G019.guard Cap36P10G020.guard))) (Exclusion.merge (Exclusion.merge Cap36P10G021.guard (Exclusion.merge Cap36P10G022.guard Cap36P10G023.guard)) (Exclusion.merge (Exclusion.merge Cap36P10G024.guard Cap36P10G025.guard) (Exclusion.merge Cap36P10G026.guard Cap36P10G027.guard)))))
theorem covers36P10 : bitmap11 10 &&& guard36P10.mask=bitmap11 10 := by decide +kernel
#print axioms covers36P10
end Erdos142UpperThirtySix
