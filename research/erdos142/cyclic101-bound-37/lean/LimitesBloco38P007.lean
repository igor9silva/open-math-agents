import FiltroOnze101
import FlorestaM38G368
import FlorestaM38G369
import FlorestaM38G370
import FlorestaM38G371
import FlorestaM38G372
import FlorestaM38G373
import FlorestaM38G374
import FlorestaM38G375
import FlorestaM38G376
import FlorestaM38G377
import FlorestaM38G378
import FlorestaM38G379
import FlorestaM38G380
import FlorestaM38G381
import FlorestaM38G382
import FlorestaM38G383
import FlorestaM38G384
import FlorestaM38G385
import FlorestaM38G386
import FlorestaM38G387
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P7 : Exclusion 37 21 18 7 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G368.guard FlorestaM38G369.guard) (Exclusion.merge FlorestaM38G370.guard (Exclusion.merge FlorestaM38G371.guard FlorestaM38G372.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G373.guard FlorestaM38G374.guard) (Exclusion.merge FlorestaM38G375.guard (Exclusion.merge FlorestaM38G376.guard FlorestaM38G377.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G378.guard FlorestaM38G379.guard) (Exclusion.merge FlorestaM38G380.guard (Exclusion.merge FlorestaM38G381.guard FlorestaM38G382.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G383.guard FlorestaM38G384.guard) (Exclusion.merge FlorestaM38G385.guard (Exclusion.merge FlorestaM38G386.guard FlorestaM38G387.guard)))))
theorem covers38P7 : bitmap11 7 &&& guard38P7.mask=bitmap11 7 := by decide +kernel
#print axioms covers38P7
end Erdos142FastThirtyEight
