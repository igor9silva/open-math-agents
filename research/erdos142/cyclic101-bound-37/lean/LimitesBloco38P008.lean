import FiltroOnze101
import FlorestaM38G388
import FlorestaM38G389
import FlorestaM38G390
import FlorestaM38G391
import FlorestaM38G392
import FlorestaM38G393
import FlorestaM38G394
import FlorestaM38G395
import FlorestaM38G396
import FlorestaM38G397
import FlorestaM38G398
import FlorestaM38G399
import FlorestaM38G400
import FlorestaM38G401
import FlorestaM38G402
import FlorestaM38G403
import FlorestaM38G404
import FlorestaM38G405
import FlorestaM38G406
import FlorestaM38G407
import FlorestaM38G408
import FlorestaM38G409
import FlorestaM38G410
import FlorestaM38G411
import FlorestaM38G412
import FlorestaM38G413
import FlorestaM38G414
import FlorestaM38G415
import FlorestaM38G416
import FlorestaM38G417
import FlorestaM38G418
import FlorestaM38G419
import FlorestaM38G420
import FlorestaM38G421
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P8 : Exclusion 37 21 18 8 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G388.guard FlorestaM38G389.guard) (Exclusion.merge FlorestaM38G390.guard FlorestaM38G391.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G392.guard FlorestaM38G393.guard) (Exclusion.merge FlorestaM38G394.guard FlorestaM38G395.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G396.guard FlorestaM38G397.guard) (Exclusion.merge FlorestaM38G398.guard FlorestaM38G399.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G400.guard FlorestaM38G401.guard) (Exclusion.merge FlorestaM38G402.guard (Exclusion.merge FlorestaM38G403.guard FlorestaM38G404.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G405.guard FlorestaM38G406.guard) (Exclusion.merge FlorestaM38G407.guard FlorestaM38G408.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G409.guard FlorestaM38G410.guard) (Exclusion.merge FlorestaM38G411.guard FlorestaM38G412.guard))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G413.guard FlorestaM38G414.guard) (Exclusion.merge FlorestaM38G415.guard FlorestaM38G416.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G417.guard FlorestaM38G418.guard) (Exclusion.merge FlorestaM38G419.guard (Exclusion.merge FlorestaM38G420.guard FlorestaM38G421.guard))))))
theorem covers38P8 : bitmap11 8 &&& guard38P8.mask=bitmap11 8 := by decide +kernel
#print axioms covers38P8
end Erdos142FastThirtyEight
