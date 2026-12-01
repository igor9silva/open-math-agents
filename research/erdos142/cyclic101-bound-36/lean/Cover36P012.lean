import FiltroOnze101
import Cap36P12G000
import Cap36P12G001
import Cap36P12G002
import Cap36P12G003
import Cap36P12G004
import Cap36P12G005
import Cap36P12G006
import Cap36P12G007
import Cap36P12G008
import Cap36P12G009
import Cap36P12G010
import Cap36P12G011
import Cap36P12G012
import Cap36P12G013
import Cap36P12G014
import Cap36P12G015
import Cap36P12G016
import Cap36P12G017
import Cap36P12G018
import Cap36P12G019
import Cap36P12G020
import Cap36P12G021
import Cap36P12G022
import Cap36P12G023
import Cap36P12G024
import Cap36P12G025
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P12 : Exclusion 36 20 18 12 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P12G000.guard (Exclusion.merge Cap36P12G001.guard Cap36P12G002.guard)) (Exclusion.merge Cap36P12G003.guard (Exclusion.merge Cap36P12G004.guard Cap36P12G005.guard))) (Exclusion.merge (Exclusion.merge Cap36P12G006.guard (Exclusion.merge Cap36P12G007.guard Cap36P12G008.guard)) (Exclusion.merge (Exclusion.merge Cap36P12G009.guard Cap36P12G010.guard) (Exclusion.merge Cap36P12G011.guard Cap36P12G012.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P12G013.guard (Exclusion.merge Cap36P12G014.guard Cap36P12G015.guard)) (Exclusion.merge Cap36P12G016.guard (Exclusion.merge Cap36P12G017.guard Cap36P12G018.guard))) (Exclusion.merge (Exclusion.merge Cap36P12G019.guard (Exclusion.merge Cap36P12G020.guard Cap36P12G021.guard)) (Exclusion.merge (Exclusion.merge Cap36P12G022.guard Cap36P12G023.guard) (Exclusion.merge Cap36P12G024.guard Cap36P12G025.guard)))))
theorem covers36P12 : bitmap11 12 &&& guard36P12.mask=bitmap11 12 := by decide +kernel
#print axioms covers36P12
end Erdos142UpperThirtySix
