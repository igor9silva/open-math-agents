import FiltroOnze101
import FlorestaM38G519
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P25 : Exclusion 37 21 18 25 := FlorestaM38G519.guard
theorem covers38P25 : bitmap11 25 &&& guard38P25.mask=bitmap11 25 := by decide +kernel
#print axioms covers38P25
end Erdos142FastThirtyEight
