import FiltroOnze101
import FlorestaM38G511
import FlorestaM38G512
import FlorestaM38G513
import FlorestaM38G514
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P18 : Exclusion 37 21 18 18 := (Exclusion.merge (Exclusion.merge FlorestaM38G511.guard FlorestaM38G512.guard) (Exclusion.merge FlorestaM38G513.guard FlorestaM38G514.guard))
theorem covers38P18 : bitmap11 18 &&& guard38P18.mask=bitmap11 18 := by decide +kernel
#print axioms covers38P18
end Erdos142FastThirtyEight
