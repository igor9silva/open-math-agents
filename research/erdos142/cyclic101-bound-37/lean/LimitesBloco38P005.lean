import FiltroOnze101
import FlorestaM38G259
import FlorestaM38G260
import FlorestaM38G261
import FlorestaM38G262
import FlorestaM38G263
import FlorestaM38G264
import FlorestaM38G265
import FlorestaM38G266
import FlorestaM38G267
import FlorestaM38G268
import FlorestaM38G269
import FlorestaM38G270
import FlorestaM38G271
import FlorestaM38G272
import FlorestaM38G273
import FlorestaM38G274
import FlorestaM38G275
import FlorestaM38G276
import FlorestaM38G277
import FlorestaM38G278
import FlorestaM38G279
import FlorestaM38G280
import FlorestaM38G281
import FlorestaM38G282
import FlorestaM38G283
import FlorestaM38G284
import FlorestaM38G285
import FlorestaM38G286
import FlorestaM38G287
import FlorestaM38G288
import FlorestaM38G289
import FlorestaM38G290
import FlorestaM38G291
import FlorestaM38G292
import FlorestaM38G293
import FlorestaM38G294
import FlorestaM38G295
import FlorestaM38G296
import FlorestaM38G297
import FlorestaM38G298
import FlorestaM38G299
import FlorestaM38G300
import FlorestaM38G301
import FlorestaM38G302
import FlorestaM38G303
import FlorestaM38G304
import FlorestaM38G305
import FlorestaM38G306
import FlorestaM38G307
import FlorestaM38G308
import FlorestaM38G309
import FlorestaM38G310
import FlorestaM38G311
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P5 : Exclusion 37 21 18 5 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G259.guard (Exclusion.merge FlorestaM38G260.guard FlorestaM38G261.guard)) (Exclusion.merge FlorestaM38G262.guard (Exclusion.merge FlorestaM38G263.guard FlorestaM38G264.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G265.guard (Exclusion.merge FlorestaM38G266.guard FlorestaM38G267.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G268.guard FlorestaM38G269.guard) (Exclusion.merge FlorestaM38G270.guard FlorestaM38G271.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G272.guard (Exclusion.merge FlorestaM38G273.guard FlorestaM38G274.guard)) (Exclusion.merge FlorestaM38G275.guard (Exclusion.merge FlorestaM38G276.guard FlorestaM38G277.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G278.guard (Exclusion.merge FlorestaM38G279.guard FlorestaM38G280.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G281.guard FlorestaM38G282.guard) (Exclusion.merge FlorestaM38G283.guard FlorestaM38G284.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G285.guard (Exclusion.merge FlorestaM38G286.guard FlorestaM38G287.guard)) (Exclusion.merge FlorestaM38G288.guard (Exclusion.merge FlorestaM38G289.guard FlorestaM38G290.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G291.guard (Exclusion.merge FlorestaM38G292.guard FlorestaM38G293.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G294.guard FlorestaM38G295.guard) (Exclusion.merge FlorestaM38G296.guard FlorestaM38G297.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G298.guard (Exclusion.merge FlorestaM38G299.guard FlorestaM38G300.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G301.guard FlorestaM38G302.guard) (Exclusion.merge FlorestaM38G303.guard FlorestaM38G304.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G305.guard (Exclusion.merge FlorestaM38G306.guard FlorestaM38G307.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G308.guard FlorestaM38G309.guard) (Exclusion.merge FlorestaM38G310.guard FlorestaM38G311.guard))))))
theorem covers38P5 : bitmap11 5 &&& guard38P5.mask=bitmap11 5 := by decide +kernel
#print axioms covers38P5
end Erdos142FastThirtyEight
