import FiltroOnze101
import FlorestaM38G518
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P22 : Exclusion 37 21 18 22 := FlorestaM38G518.guard
theorem covers38P22 : bitmap11 22 &&& guard38P22.mask=bitmap11 22 := by decide +kernel
#print axioms covers38P22
end Erdos142FastThirtyEight
