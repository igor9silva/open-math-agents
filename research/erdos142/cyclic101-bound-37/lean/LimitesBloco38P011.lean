import FiltroOnze101
import FlorestaM38G471
import FlorestaM38G472
import FlorestaM38G473
import FlorestaM38G474
import FlorestaM38G475
import FlorestaM38G476
import FlorestaM38G477
import FlorestaM38G478
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P11 : Exclusion 37 21 18 11 := (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G471.guard FlorestaM38G472.guard) (Exclusion.merge FlorestaM38G473.guard FlorestaM38G474.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G475.guard FlorestaM38G476.guard) (Exclusion.merge FlorestaM38G477.guard FlorestaM38G478.guard)))
theorem covers38P11 : bitmap11 11 &&& guard38P11.mask=bitmap11 11 := by decide +kernel
#print axioms covers38P11
end Erdos142FastThirtyEight
