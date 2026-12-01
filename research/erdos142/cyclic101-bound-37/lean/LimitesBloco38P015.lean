import FiltroOnze101
import FlorestaM38G510
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P15 : Exclusion 37 21 18 15 := FlorestaM38G510.guard
theorem covers38P15 : bitmap11 15 &&& guard38P15.mask=bitmap11 15 := by decide +kernel
#print axioms covers38P15
end Erdos142FastThirtyEight
