import FiltroOnze101
import Cap36P09G000
import Cap36P09G001
import Cap36P09G002
import Cap36P09G003
import Cap36P09G004
import Cap36P09G005
import Cap36P09G006
import Cap36P09G007
import Cap36P09G008
import Cap36P09G009
import Cap36P09G010
import Cap36P09G011
import Cap36P09G012
import Cap36P09G013
import Cap36P09G014
import Cap36P09G015
import Cap36P09G016
import Cap36P09G017
import Cap36P09G018
import Cap36P09G019
import Cap36P09G020
import Cap36P09G021
import Cap36P09G022
import Cap36P09G023
import Cap36P09G024
import Cap36P09G025
import Cap36P09G026
import Cap36P09G027
import Cap36P09G028
import Cap36P09G029
import Cap36P09G030
import Cap36P09G031
import Cap36P09G032
import Cap36P09G033
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P9 : Exclusion 36 20 18 9 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P09G000.guard Cap36P09G001.guard) (Exclusion.merge Cap36P09G002.guard Cap36P09G003.guard)) (Exclusion.merge (Exclusion.merge Cap36P09G004.guard Cap36P09G005.guard) (Exclusion.merge Cap36P09G006.guard Cap36P09G007.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P09G008.guard Cap36P09G009.guard) (Exclusion.merge Cap36P09G010.guard Cap36P09G011.guard)) (Exclusion.merge (Exclusion.merge Cap36P09G012.guard Cap36P09G013.guard) (Exclusion.merge Cap36P09G014.guard (Exclusion.merge Cap36P09G015.guard Cap36P09G016.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P09G017.guard Cap36P09G018.guard) (Exclusion.merge Cap36P09G019.guard Cap36P09G020.guard)) (Exclusion.merge (Exclusion.merge Cap36P09G021.guard Cap36P09G022.guard) (Exclusion.merge Cap36P09G023.guard Cap36P09G024.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P09G025.guard Cap36P09G026.guard) (Exclusion.merge Cap36P09G027.guard Cap36P09G028.guard)) (Exclusion.merge (Exclusion.merge Cap36P09G029.guard Cap36P09G030.guard) (Exclusion.merge Cap36P09G031.guard (Exclusion.merge Cap36P09G032.guard Cap36P09G033.guard))))))
theorem covers36P9 : bitmap11 9 &&& guard36P9.mask=bitmap11 9 := by decide +kernel
#print axioms covers36P9
end Erdos142UpperThirtySix
