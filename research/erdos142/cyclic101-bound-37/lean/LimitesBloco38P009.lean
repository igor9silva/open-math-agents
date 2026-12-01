import FiltroOnze101
import FlorestaM38G422
import FlorestaM38G423
import FlorestaM38G424
import FlorestaM38G425
import FlorestaM38G426
import FlorestaM38G427
import FlorestaM38G428
import FlorestaM38G429
import FlorestaM38G430
import FlorestaM38G431
import FlorestaM38G432
import FlorestaM38G433
import FlorestaM38G434
import FlorestaM38G435
import FlorestaM38G436
import FlorestaM38G437
import FlorestaM38G438
import FlorestaM38G439
import FlorestaM38G440
import FlorestaM38G441
import FlorestaM38G442
import FlorestaM38G443
import FlorestaM38G444
import FlorestaM38G445
import FlorestaM38G446
import FlorestaM38G447
import FlorestaM38G448
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P9 : Exclusion 37 21 18 9 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G422.guard (Exclusion.merge FlorestaM38G423.guard FlorestaM38G424.guard)) (Exclusion.merge FlorestaM38G425.guard (Exclusion.merge FlorestaM38G426.guard FlorestaM38G427.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G428.guard (Exclusion.merge FlorestaM38G429.guard FlorestaM38G430.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G431.guard FlorestaM38G432.guard) (Exclusion.merge FlorestaM38G433.guard FlorestaM38G434.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G435.guard (Exclusion.merge FlorestaM38G436.guard FlorestaM38G437.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G438.guard FlorestaM38G439.guard) (Exclusion.merge FlorestaM38G440.guard FlorestaM38G441.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G442.guard (Exclusion.merge FlorestaM38G443.guard FlorestaM38G444.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G445.guard FlorestaM38G446.guard) (Exclusion.merge FlorestaM38G447.guard FlorestaM38G448.guard)))))
theorem covers38P9 : bitmap11 9 &&& guard38P9.mask=bitmap11 9 := by decide +kernel
#print axioms covers38P9
end Erdos142FastThirtyEight
