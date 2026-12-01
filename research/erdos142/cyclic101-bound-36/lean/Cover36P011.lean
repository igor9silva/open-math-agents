import FiltroOnze101
import Cap36P11G000
import Cap36P11G001
import Cap36P11G002
import Cap36P11G003
import Cap36P11G004
import Cap36P11G005
import Cap36P11G006
import Cap36P11G007
import Cap36P11G008
namespace Erdos142UpperThirtySix
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def guard36P11 : Exclusion 36 20 18 11 := (Exclusion.merge (Exclusion.merge (Exclusion.merge Cap36P11G000.guard Cap36P11G001.guard) (Exclusion.merge Cap36P11G002.guard Cap36P11G003.guard)) (Exclusion.merge (Exclusion.merge Cap36P11G004.guard Cap36P11G005.guard) (Exclusion.merge Cap36P11G006.guard (Exclusion.merge Cap36P11G007.guard Cap36P11G008.guard))))
theorem covers36P11 : bitmap11 11 &&& guard36P11.mask=bitmap11 11 := by decide +kernel
#print axioms covers36P11
end Erdos142UpperThirtySix
