import FiltroOnze101
import FlorestaM38G517
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P21 : Exclusion 37 21 18 21 := FlorestaM38G517.guard
theorem covers38P21 : bitmap11 21 &&& guard38P21.mask=bitmap11 21 := by decide +kernel
#print axioms covers38P21
end Erdos142FastThirtyEight
