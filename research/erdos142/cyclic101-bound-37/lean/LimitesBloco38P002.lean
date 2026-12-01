import FiltroOnze101
import FlorestaM38G090
import FlorestaM38G091
import FlorestaM38G092
import FlorestaM38G093
import FlorestaM38G094
import FlorestaM38G095
import FlorestaM38G096
import FlorestaM38G097
import FlorestaM38G098
import FlorestaM38G099
import FlorestaM38G100
import FlorestaM38G101
import FlorestaM38G102
import FlorestaM38G103
import FlorestaM38G104
import FlorestaM38G105
import FlorestaM38G106
import FlorestaM38G107
import FlorestaM38G108
import FlorestaM38G109
import FlorestaM38G110
import FlorestaM38G111
import FlorestaM38G112
import FlorestaM38G113
import FlorestaM38G114
import FlorestaM38G115
import FlorestaM38G116
import FlorestaM38G117
import FlorestaM38G118
import FlorestaM38G119
import FlorestaM38G120
import FlorestaM38G121
import FlorestaM38G122
import FlorestaM38G123
import FlorestaM38G124
import FlorestaM38G125
import FlorestaM38G126
import FlorestaM38G127
import FlorestaM38G128
import FlorestaM38G129
import FlorestaM38G130
import FlorestaM38G131
import FlorestaM38G132
import FlorestaM38G133
import FlorestaM38G134
import FlorestaM38G135
import FlorestaM38G136
import FlorestaM38G137
import FlorestaM38G138
import FlorestaM38G139
import FlorestaM38G140
import FlorestaM38G141
import FlorestaM38G142
namespace Erdos142FastThirtyEight
open Erdos142QuarterForest Erdos142PackedEleven
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard38P2 : Exclusion 37 21 18 2 := (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G090.guard (Exclusion.merge FlorestaM38G091.guard FlorestaM38G092.guard)) (Exclusion.merge FlorestaM38G093.guard (Exclusion.merge FlorestaM38G094.guard FlorestaM38G095.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G096.guard (Exclusion.merge FlorestaM38G097.guard FlorestaM38G098.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G099.guard FlorestaM38G100.guard) (Exclusion.merge FlorestaM38G101.guard FlorestaM38G102.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G103.guard (Exclusion.merge FlorestaM38G104.guard FlorestaM38G105.guard)) (Exclusion.merge FlorestaM38G106.guard (Exclusion.merge FlorestaM38G107.guard FlorestaM38G108.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G109.guard (Exclusion.merge FlorestaM38G110.guard FlorestaM38G111.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G112.guard FlorestaM38G113.guard) (Exclusion.merge FlorestaM38G114.guard FlorestaM38G115.guard))))) (Exclusion.merge (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G116.guard (Exclusion.merge FlorestaM38G117.guard FlorestaM38G118.guard)) (Exclusion.merge FlorestaM38G119.guard (Exclusion.merge FlorestaM38G120.guard FlorestaM38G121.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G122.guard (Exclusion.merge FlorestaM38G123.guard FlorestaM38G124.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G125.guard FlorestaM38G126.guard) (Exclusion.merge FlorestaM38G127.guard FlorestaM38G128.guard)))) (Exclusion.merge (Exclusion.merge (Exclusion.merge FlorestaM38G129.guard (Exclusion.merge FlorestaM38G130.guard FlorestaM38G131.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G132.guard FlorestaM38G133.guard) (Exclusion.merge FlorestaM38G134.guard FlorestaM38G135.guard))) (Exclusion.merge (Exclusion.merge FlorestaM38G136.guard (Exclusion.merge FlorestaM38G137.guard FlorestaM38G138.guard)) (Exclusion.merge (Exclusion.merge FlorestaM38G139.guard FlorestaM38G140.guard) (Exclusion.merge FlorestaM38G141.guard FlorestaM38G142.guard))))))
theorem covers38P2 : bitmap11 2 &&& guard38P2.mask=bitmap11 2 := by decide +kernel
#print axioms covers38P2
end Erdos142FastThirtyEight
