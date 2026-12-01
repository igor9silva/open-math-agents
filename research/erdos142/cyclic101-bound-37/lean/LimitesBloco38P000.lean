import FiltroOnze101
import FlorestaM38G000
import FlorestaM38G001
import FlorestaM38G002
import FlorestaM38G003
import FlorestaM38G004
import FlorestaM38G005
import FlorestaM38G006
import FlorestaM38G007
import FlorestaM38G008
import FlorestaM38G009
import FlorestaM38G010
import FlorestaM38G011
import FlorestaM38G012
import FlorestaM38G013
import FlorestaM38G014
import FlorestaM38G015
import FlorestaM38G016
import FlorestaM38G017
import FlorestaM38G018
import FlorestaM38G019
import FlorestaM38G020
import FlorestaM38G021
import FlorestaM38G022
import FlorestaM38G023
import FlorestaM38G024
import FlorestaM38G025
import FlorestaM38G026
import FlorestaM38G027
import FlorestaM38G028
import FlorestaM38G029
import FlorestaM38G030
import FlorestaM38G031
import FlorestaM38G032
import FlorestaM38G033
import FlorestaM38G034
import FlorestaM38G035
import FlorestaM38G036
import FlorestaM38G037
import FlorestaM38G038
import FlorestaM38G039
import FlorestaM38G040
import FlorestaM38G041
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P0 : Exclusion 37 21 18 0 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G000.guard FlorestaM38G001.guard) (Exclusion.merge FlorestaM38G002.guard (Exclusion.merge FlorestaM38G003.guard FlorestaM38G004.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G005.guard FlorestaM38G006.guard) (Exclusion.merge FlorestaM38G007.guard (Exclusion.merge FlorestaM38G008.guard FlorestaM38G009.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G010.guard FlorestaM38G011.guard) (Exclusion.merge FlorestaM38G012.guard (Exclusion.merge FlorestaM38G013.guard FlorestaM38G014.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G015.guard (Exclusion.merge FlorestaM38G016.guard FlorestaM38G017.guard)) (Exclusion.merge FlorestaM38G018.guard (Exclusion.merge FlorestaM38G019.guard FlorestaM38G020.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G021.guard FlorestaM38G022.guard) (Exclusion.merge FlorestaM38G023.guard (Exclusion.merge FlorestaM38G024.guard FlorestaM38G025.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G026.guard FlorestaM38G027.guard) (Exclusion.merge FlorestaM38G028.guard (Exclusion.merge FlorestaM38G029.guard FlorestaM38G030.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G031.guard FlorestaM38G032.guard) (Exclusion.merge FlorestaM38G033.guard (Exclusion.merge FlorestaM38G034.guard FlorestaM38G035.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G036.guard (Exclusion.merge FlorestaM38G037.guard FlorestaM38G038.guard)) (Exclusion.merge FlorestaM38G039.guard (Exclusion.merge FlorestaM38G040.guard FlorestaM38G041.guard))))))
theorem covers38P0 : bitmap11 0 &&& guard38P0.mask=bitmap11 0 := by decide +kernel
#print axioms covers38P0
end Erdos142FastThirtyEight
