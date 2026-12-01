import FiltroOnze101
import FlorestaM38G506
import FlorestaM38G507
import FlorestaM38G508
import FlorestaM38G509
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P14 : Exclusion 37 21 18 14 := (Exclusion.merge (Exclusion.merge FlorestaM38G506.guard FlorestaM38G507.guard) (Exclusion.merge FlorestaM38G508.guard FlorestaM38G509.guard))
theorem covers38P14 : bitmap11 14 &&& guard38P14.mask=bitmap11 14 := by decide +kernel
#print axioms covers38P14
end Erdos142FastThirtyEight
