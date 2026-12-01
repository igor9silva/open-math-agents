import FiltroOnze101
import FlorestaM38G042
import FlorestaM38G043
import FlorestaM38G044
import FlorestaM38G045
import FlorestaM38G046
import FlorestaM38G047
import FlorestaM38G048
import FlorestaM38G049
import FlorestaM38G050
import FlorestaM38G051
import FlorestaM38G052
import FlorestaM38G053
import FlorestaM38G054
import FlorestaM38G055
import FlorestaM38G056
import FlorestaM38G057
import FlorestaM38G058
import FlorestaM38G059
import FlorestaM38G060
import FlorestaM38G061
import FlorestaM38G062
import FlorestaM38G063
import FlorestaM38G064
import FlorestaM38G065
import FlorestaM38G066
import FlorestaM38G067
import FlorestaM38G068
import FlorestaM38G069
import FlorestaM38G070
import FlorestaM38G071
import FlorestaM38G072
import FlorestaM38G073
import FlorestaM38G074
import FlorestaM38G075
import FlorestaM38G076
import FlorestaM38G077
import FlorestaM38G078
import FlorestaM38G079
import FlorestaM38G080
import FlorestaM38G081
import FlorestaM38G082
import FlorestaM38G083
import FlorestaM38G084
import FlorestaM38G085
import FlorestaM38G086
import FlorestaM38G087
import FlorestaM38G088
import FlorestaM38G089
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P1 : Exclusion 37 21 18 1 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G042.guard (Exclusion.merge FlorestaM38G043.guard FlorestaM38G044.guard)) (Exclusion.merge FlorestaM38G045.guard (Exclusion.merge FlorestaM38G046.guard FlorestaM38G047.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G048.guard (Exclusion.merge FlorestaM38G049.guard FlorestaM38G050.guard)) (Exclusion.merge FlorestaM38G051.guard (Exclusion.merge FlorestaM38G052.guard FlorestaM38G053.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G054.guard (Exclusion.merge FlorestaM38G055.guard FlorestaM38G056.guard)) (Exclusion.merge FlorestaM38G057.guard (Exclusion.merge FlorestaM38G058.guard FlorestaM38G059.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G060.guard (Exclusion.merge FlorestaM38G061.guard FlorestaM38G062.guard)) (Exclusion.merge FlorestaM38G063.guard (Exclusion.merge FlorestaM38G064.guard FlorestaM38G065.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G066.guard (Exclusion.merge FlorestaM38G067.guard FlorestaM38G068.guard)) (Exclusion.merge FlorestaM38G069.guard (Exclusion.merge FlorestaM38G070.guard FlorestaM38G071.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G072.guard (Exclusion.merge FlorestaM38G073.guard FlorestaM38G074.guard)) (Exclusion.merge FlorestaM38G075.guard (Exclusion.merge FlorestaM38G076.guard FlorestaM38G077.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G078.guard (Exclusion.merge FlorestaM38G079.guard FlorestaM38G080.guard)) (Exclusion.merge FlorestaM38G081.guard (Exclusion.merge FlorestaM38G082.guard FlorestaM38G083.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G084.guard (Exclusion.merge FlorestaM38G085.guard FlorestaM38G086.guard)) (Exclusion.merge FlorestaM38G087.guard (Exclusion.merge FlorestaM38G088.guard FlorestaM38G089.guard))))))
theorem covers38P1 : bitmap11 1 &&& guard38P1.mask=bitmap11 1 := by decide +kernel
#print axioms covers38P1
end Erdos142FastThirtyEight
