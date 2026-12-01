import FiltroOnze101
import FlorestaM38G312
import FlorestaM38G313
import FlorestaM38G314
import FlorestaM38G315
import FlorestaM38G316
import FlorestaM38G317
import FlorestaM38G318
import FlorestaM38G319
import FlorestaM38G320
import FlorestaM38G321
import FlorestaM38G322
import FlorestaM38G323
import FlorestaM38G324
import FlorestaM38G325
import FlorestaM38G326
import FlorestaM38G327
import FlorestaM38G328
import FlorestaM38G329
import FlorestaM38G330
import FlorestaM38G331
import FlorestaM38G332
import FlorestaM38G333
import FlorestaM38G334
import FlorestaM38G335
import FlorestaM38G336
import FlorestaM38G337
import FlorestaM38G338
import FlorestaM38G339
import FlorestaM38G340
import FlorestaM38G341
import FlorestaM38G342
import FlorestaM38G343
import FlorestaM38G344
import FlorestaM38G345
import FlorestaM38G346
import FlorestaM38G347
import FlorestaM38G348
import FlorestaM38G349
import FlorestaM38G350
import FlorestaM38G351
import FlorestaM38G352
import FlorestaM38G353
import FlorestaM38G354
import FlorestaM38G355
import FlorestaM38G356
import FlorestaM38G357
import FlorestaM38G358
import FlorestaM38G359
import FlorestaM38G360
import FlorestaM38G361
import FlorestaM38G362
import FlorestaM38G363
import FlorestaM38G364
import FlorestaM38G365
import FlorestaM38G366
import FlorestaM38G367
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P6 : Exclusion 37 21 18 6 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G312.guard (Exclusion.merge FlorestaM38G313.guard FlorestaM38G314.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G315.guard FlorestaM38G316.guard) (Exclusion.merge FlorestaM38G317.guard FlorestaM38G318.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G319.guard (Exclusion.merge FlorestaM38G320.guard FlorestaM38G321.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G322.guard FlorestaM38G323.guard) (Exclusion.merge FlorestaM38G324.guard FlorestaM38G325.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G326.guard (Exclusion.merge FlorestaM38G327.guard FlorestaM38G328.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G329.guard FlorestaM38G330.guard) (Exclusion.merge FlorestaM38G331.guard FlorestaM38G332.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G333.guard (Exclusion.merge FlorestaM38G334.guard FlorestaM38G335.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G336.guard FlorestaM38G337.guard) (Exclusion.merge FlorestaM38G338.guard FlorestaM38G339.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G340.guard (Exclusion.merge FlorestaM38G341.guard FlorestaM38G342.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G343.guard FlorestaM38G344.guard) (Exclusion.merge FlorestaM38G345.guard FlorestaM38G346.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G347.guard (Exclusion.merge FlorestaM38G348.guard FlorestaM38G349.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G350.guard FlorestaM38G351.guard) (Exclusion.merge FlorestaM38G352.guard FlorestaM38G353.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G354.guard (Exclusion.merge FlorestaM38G355.guard FlorestaM38G356.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G357.guard FlorestaM38G358.guard) (Exclusion.merge FlorestaM38G359.guard FlorestaM38G360.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G361.guard (Exclusion.merge FlorestaM38G362.guard FlorestaM38G363.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G364.guard FlorestaM38G365.guard) (Exclusion.merge FlorestaM38G366.guard FlorestaM38G367.guard))))))
theorem covers38P6 : bitmap11 6 &&& guard38P6.mask=bitmap11 6 := by decide +kernel
#print axioms covers38P6
end Erdos142FastThirtyEight
