import FiltroOnze101
import FlorestaM38G449
import FlorestaM38G450
import FlorestaM38G451
import FlorestaM38G452
import FlorestaM38G453
import FlorestaM38G454
import FlorestaM38G455
import FlorestaM38G456
import FlorestaM38G457
import FlorestaM38G458
import FlorestaM38G459
import FlorestaM38G460
import FlorestaM38G461
import FlorestaM38G462
import FlorestaM38G463
import FlorestaM38G464
import FlorestaM38G465
import FlorestaM38G466
import FlorestaM38G467
import FlorestaM38G468
import FlorestaM38G469
import FlorestaM38G470
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P10 : Exclusion 37 21 18 10 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G449.guard FlorestaM38G450.guard) (Exclusion.merge FlorestaM38G451.guard (Exclusion.merge FlorestaM38G452.guard FlorestaM38G453.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G454.guard (Exclusion.merge FlorestaM38G455.guard FlorestaM38G456.guard)) (Exclusion.merge FlorestaM38G457.guard (Exclusion.merge FlorestaM38G458.guard FlorestaM38G459.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G460.guard FlorestaM38G461.guard) (Exclusion.merge FlorestaM38G462.guard (Exclusion.merge FlorestaM38G463.guard FlorestaM38G464.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G465.guard (Exclusion.merge FlorestaM38G466.guard FlorestaM38G467.guard)) (Exclusion.merge FlorestaM38G468.guard (Exclusion.merge FlorestaM38G469.guard FlorestaM38G470.guard)))))
theorem covers38P10 : bitmap11 10 &&& guard38P10.mask=bitmap11 10 := by decide +kernel
#print axioms covers38P10
end Erdos142FastThirtyEight
