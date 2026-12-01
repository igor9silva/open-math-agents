import FiltroOnze101
import FlorestaM38G143
import FlorestaM38G144
import FlorestaM38G145
import FlorestaM38G146
import FlorestaM38G147
import FlorestaM38G148
import FlorestaM38G149
import FlorestaM38G150
import FlorestaM38G151
import FlorestaM38G152
import FlorestaM38G153
import FlorestaM38G154
import FlorestaM38G155
import FlorestaM38G156
import FlorestaM38G157
import FlorestaM38G158
import FlorestaM38G159
import FlorestaM38G160
import FlorestaM38G161
import FlorestaM38G162
import FlorestaM38G163
import FlorestaM38G164
import FlorestaM38G165
import FlorestaM38G166
import FlorestaM38G167
import FlorestaM38G168
import FlorestaM38G169
import FlorestaM38G170
import FlorestaM38G171
import FlorestaM38G172
import FlorestaM38G173
import FlorestaM38G174
import FlorestaM38G175
import FlorestaM38G176
import FlorestaM38G177
import FlorestaM38G178
import FlorestaM38G179
import FlorestaM38G180
import FlorestaM38G181
import FlorestaM38G182
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P3 : Exclusion 37 21 18 3 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G143.guard FlorestaM38G144.guard) (Exclusion.merge FlorestaM38G145.guard (Exclusion.merge FlorestaM38G146.guard FlorestaM38G147.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G148.guard FlorestaM38G149.guard) (Exclusion.merge FlorestaM38G150.guard (Exclusion.merge FlorestaM38G151.guard FlorestaM38G152.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G153.guard FlorestaM38G154.guard) (Exclusion.merge FlorestaM38G155.guard (Exclusion.merge FlorestaM38G156.guard FlorestaM38G157.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G158.guard FlorestaM38G159.guard) (Exclusion.merge FlorestaM38G160.guard (Exclusion.merge FlorestaM38G161.guard FlorestaM38G162.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G163.guard FlorestaM38G164.guard) (Exclusion.merge FlorestaM38G165.guard (Exclusion.merge FlorestaM38G166.guard FlorestaM38G167.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G168.guard FlorestaM38G169.guard) (Exclusion.merge FlorestaM38G170.guard (Exclusion.merge FlorestaM38G171.guard FlorestaM38G172.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G173.guard FlorestaM38G174.guard) (Exclusion.merge FlorestaM38G175.guard (Exclusion.merge FlorestaM38G176.guard FlorestaM38G177.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G178.guard FlorestaM38G179.guard) (Exclusion.merge FlorestaM38G180.guard (Exclusion.merge FlorestaM38G181.guard FlorestaM38G182.guard))))))
theorem covers38P3 : bitmap11 3 &&& guard38P3.mask=bitmap11 3 := by decide +kernel
#print axioms covers38P3
end Erdos142FastThirtyEight
