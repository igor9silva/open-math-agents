import FiltroOnze101
import Cap35P07G000
import Cap35P07G001
import Cap35P07G002
import Cap35P07G003
import Cap35P07G004
import Cap35P07G005
import Cap35P07G006
import Cap35P07G007
import Cap35P07G008
import Cap35P07G009
import Cap35P07G010
import Cap35P07G011
import Cap35P07G012
import Cap35P07G013
import Cap35P07G014
import Cap35P07G015
import Cap35P07G016
import Cap35P07G017
import Cap35P07G018
import Cap35P07G019
import Cap35P07G020
import Cap35P07G021
import Cap35P07G022
import Cap35P07G023
import Cap35P07G024
import Cap35P07G025
import Cap35P07G026
import Cap35P07G027
import Cap35P07G028
import Cap35P07G029
import Cap35P07G030
import Cap35P07G031
import Cap35P07G032
import Cap35P07G033
import Cap35P07G034
import Cap35P07G035
import Cap35P07G036
import Cap35P07G037
namespace Erdos142UpperThirtyFive
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard35P7 : Exclusion 35 20 18 7 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P07G000.guard Cap35P07G001.guard) (Exclusion.merge Cap35P07G002.guard Cap35P07G003.guard)) (Exclusion.merge (Exclusion.merge Cap35P07G004.guard Cap35P07G005.guard) (Exclusion.merge Cap35P07G006.guard (Exclusion.merge Cap35P07G007.guard Cap35P07G008.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P07G009.guard Cap35P07G010.guard) (Exclusion.merge Cap35P07G011.guard (Exclusion.merge Cap35P07G012.guard Cap35P07G013.guard))) (Exclusion.merge (Exclusion.merge Cap35P07G014.guard Cap35P07G015.guard) (Exclusion.merge Cap35P07G016.guard (Exclusion.merge Cap35P07G017.guard Cap35P07G018.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P07G019.guard Cap35P07G020.guard) (Exclusion.merge Cap35P07G021.guard Cap35P07G022.guard)) (Exclusion.merge (Exclusion.merge Cap35P07G023.guard Cap35P07G024.guard) (Exclusion.merge Cap35P07G025.guard (Exclusion.merge Cap35P07G026.guard Cap35P07G027.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap35P07G028.guard Cap35P07G029.guard) (Exclusion.merge Cap35P07G030.guard (Exclusion.merge Cap35P07G031.guard Cap35P07G032.guard))) (Exclusion.merge (Exclusion.merge Cap35P07G033.guard Cap35P07G034.guard) (Exclusion.merge Cap35P07G035.guard (Exclusion.merge Cap35P07G036.guard Cap35P07G037.guard))))))
theorem covers35P7 : bitmap11 7 &&& guard35P7.mask=bitmap11 7 := by decide +kernel
#print axioms covers35P7
end Erdos142UpperThirtyFive
