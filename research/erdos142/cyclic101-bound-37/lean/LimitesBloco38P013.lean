import FiltroOnze101
import FlorestaM38G499
import FlorestaM38G500
import FlorestaM38G501
import FlorestaM38G502
import FlorestaM38G503
import FlorestaM38G504
import FlorestaM38G505
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P13 : Exclusion 37 21 18 13 := (Exclusion.merge (Exclusion.merge FlorestaM38G499.guard (Exclusion.merge FlorestaM38G500.guard FlorestaM38G501.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G502.guard FlorestaM38G503.guard) (Exclusion.merge FlorestaM38G504.guard FlorestaM38G505.guard)))
theorem covers38P13 : bitmap11 13 &&& guard38P13.mask=bitmap11 13 := by decide +kernel
#print axioms covers38P13
end Erdos142FastThirtyEight
