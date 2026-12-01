import FiltroOnze101
import FlorestaM38G516
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P20 : Exclusion 37 21 18 20 := FlorestaM38G516.guard
theorem covers38P20 : bitmap11 20 &&& guard38P20.mask=bitmap11 20 := by decide +kernel
#print axioms covers38P20
end Erdos142FastThirtyEight
