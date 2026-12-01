import FiltroOnze101
import Cap36P13G000
import Cap36P13G001
import Cap36P13G002
import Cap36P13G003
import Cap36P13G004
import Cap36P13G005
import Cap36P13G006
import Cap36P13G007
import Cap36P13G008
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P13 : Exclusion 36 20 18 13 := (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P13G000.guard Cap36P13G001.guard) (Exclusion.merge Cap36P13G002.guard Cap36P13G003.guard)) (Exclusion.merge (Exclusion.merge Cap36P13G004.guard Cap36P13G005.guard) (Exclusion.merge Cap36P13G006.guard (Exclusion.merge Cap36P13G007.guard Cap36P13G008.guard))))
theorem covers36P13 : bitmap11 13 &&& guard36P13.mask=bitmap11 13 := by decide +kernel
#print axioms covers36P13
end Erdos142UpperThirtySix
