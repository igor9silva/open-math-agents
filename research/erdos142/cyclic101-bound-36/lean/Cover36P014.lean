import FiltroOnze101
import Cap36P14G000
import Cap36P14G001
import Cap36P14G002
import Cap36P14G003
import Cap36P14G004
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P14 : Exclusion 36 20 18 14 := (Exclusion.merge (Exclusion.merge Cap36P14G000.guard Cap36P14G001.guard) (Exclusion.merge Cap36P14G002.guard (Exclusion.merge Cap36P14G003.guard Cap36P14G004.guard)))
theorem covers36P14 : bitmap11 14 &&& guard36P14.mask=bitmap11 14 := by decide +kernel
#print axioms covers36P14
end Erdos142UpperThirtySix
