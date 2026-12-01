import FiltroOnze101
import Cap36P18G000
import Cap36P18G001
import Cap36P18G002
import Cap36P18G003
import Cap36P18G004
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P18 : Exclusion 36 20 18 18 := (Exclusion.merge (Exclusion.merge Cap36P18G000.guard Cap36P18G001.guard) (Exclusion.merge Cap36P18G002.guard (Exclusion.merge Cap36P18G003.guard Cap36P18G004.guard)))
theorem covers36P18 : bitmap11 18 &&& guard36P18.mask=bitmap11 18 := by decide +kernel
#print axioms covers36P18
end Erdos142UpperThirtySix
