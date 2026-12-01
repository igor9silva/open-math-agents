import FiltroOnze101
import FlorestaM38G479
import FlorestaM38G480
import FlorestaM38G481
import FlorestaM38G482
import FlorestaM38G483
import FlorestaM38G484
import FlorestaM38G485
import FlorestaM38G486
import FlorestaM38G487
import FlorestaM38G488
import FlorestaM38G489
import FlorestaM38G490
import FlorestaM38G491
import FlorestaM38G492
import FlorestaM38G493
import FlorestaM38G494
import FlorestaM38G495
import FlorestaM38G496
import FlorestaM38G497
import FlorestaM38G498
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P12 : Exclusion 37 21 18 12 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G479.guard FlorestaM38G480.guard) (Exclusion.merge FlorestaM38G481.guard (Exclusion.merge FlorestaM38G482.guard FlorestaM38G483.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G484.guard FlorestaM38G485.guard) (Exclusion.merge FlorestaM38G486.guard (Exclusion.merge FlorestaM38G487.guard FlorestaM38G488.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G489.guard FlorestaM38G490.guard) (Exclusion.merge FlorestaM38G491.guard (Exclusion.merge FlorestaM38G492.guard FlorestaM38G493.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G494.guard FlorestaM38G495.guard) (Exclusion.merge FlorestaM38G496.guard (Exclusion.merge FlorestaM38G497.guard FlorestaM38G498.guard)))))
theorem covers38P12 : bitmap11 12 &&& guard38P12.mask=bitmap11 12 := by decide +kernel
#print axioms covers38P12
end Erdos142FastThirtyEight
