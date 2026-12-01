import FiltroOnze101
import Cap36P07G000
import Cap36P07G001
import Cap36P07G002
import Cap36P07G003
import Cap36P07G004
import Cap36P07G005
import Cap36P07G006
import Cap36P07G007
import Cap36P07G008
import Cap36P07G009
import Cap36P07G010
import Cap36P07G011
import Cap36P07G012
import Cap36P07G013
import Cap36P07G014
import Cap36P07G015
import Cap36P07G016
import Cap36P07G017
import Cap36P07G018
import Cap36P07G019
import Cap36P07G020
import Cap36P07G021
import Cap36P07G022
import Cap36P07G023
import Cap36P07G024
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P7 : Exclusion 36 20 18 7 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P07G000.guard (Exclusion.merge Cap36P07G001.guard Cap36P07G002.guard)) (Exclusion.merge Cap36P07G003.guard (Exclusion.merge Cap36P07G004.guard Cap36P07G005.guard))) (Exclusion.merge (Exclusion.merge Cap36P07G006.guard (Exclusion.merge Cap36P07G007.guard Cap36P07G008.guard)) (Exclusion.merge Cap36P07G009.guard (Exclusion.merge Cap36P07G010.guard Cap36P07G011.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P07G012.guard (Exclusion.merge Cap36P07G013.guard Cap36P07G014.guard)) (Exclusion.merge Cap36P07G015.guard (Exclusion.merge Cap36P07G016.guard Cap36P07G017.guard))) (Exclusion.merge (Exclusion.merge Cap36P07G018.guard (Exclusion.merge Cap36P07G019.guard Cap36P07G020.guard)) (Exclusion.merge (Exclusion.merge Cap36P07G021.guard Cap36P07G022.guard) (Exclusion.merge Cap36P07G023.guard Cap36P07G024.guard)))))
theorem covers36P7 : bitmap11 7 &&& guard36P7.mask=bitmap11 7 := by decide +kernel
#print axioms covers36P7
end Erdos142UpperThirtySix
