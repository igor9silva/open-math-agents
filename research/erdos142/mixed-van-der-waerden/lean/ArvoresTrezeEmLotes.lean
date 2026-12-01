import LoteDeProgressoes13Parte01
import LoteDeProgressoes13Parte02
import LoteDeProgressoes13Parte03
import LoteDeProgressoes13Parte04
import LoteDeProgressoes13Parte05
import LoteDeProgressoes13Parte06
import LoteDeProgressoes13Parte07
import LoteDeProgressoes13Parte08
import LoteDeProgressoes13Parte09
import LoteDeProgressoes13Parte10
import LoteDeProgressoes13Parte11
import LoteDeProgressoes13Parte12
import LoteDeProgressoes13Parte13
import LoteDeProgressoes13Parte14
import LoteDeProgressoes13Parte15
import LoteDeProgressoes13Parte16
import LoteDeProgressoes13Parte17
import LoteDeProgressoes13Parte18
import LoteDeProgressoes13Parte19
import LoteDeProgressoes13Parte20

namespace Erdos142DomainProof.P13Lotes
theorem domains_exhausted {a b : ℕ} (sorted : a ≤ b) (high : b < 13) :
    ¬survives 13 159 (rowFamily 13 10 a b) := by
  have small : a < 13 := sorted.trans_lt high
  interval_cases a
  · interval_cases b
    · exact excludes_13_0_0
    · exact excludes_13_0_1
    · exact excludes_13_0_2
    · exact excludes_13_0_3
    · exact excludes_13_0_4
    · exact excludes_13_0_5
    · exact excludes_13_0_6
    · exact excludes_13_0_7
    · exact excludes_13_0_8
    · exact excludes_13_0_9
    · exact excludes_13_0_10
    · exact excludes_13_0_11
    · exact excludes_13_0_12
  · interval_cases b
    · exact excludes_13_1_1
    · exact excludes_13_1_2
    · exact excludes_13_1_3
    · exact excludes_13_1_4
    · exact excludes_13_1_5
    · exact excludes_13_1_6
    · exact excludes_13_1_7
    · exact excludes_13_1_8
    · exact excludes_13_1_9
    · exact excludes_13_1_10
    · exact excludes_13_1_11
    · exact excludes_13_1_12
  · interval_cases b
    · exact excludes_13_2_2
    · exact excludes_13_2_3
    · exact excludes_13_2_4
    · exact excludes_13_2_5
    · exact excludes_13_2_6
    · exact excludes_13_2_7
    · exact excludes_13_2_8
    · exact excludes_13_2_9
    · exact excludes_13_2_10
    · exact excludes_13_2_11
    · exact excludes_13_2_12
  · interval_cases b
    · exact excludes_13_3_3
    · exact excludes_13_3_4
    · exact excludes_13_3_5
    · exact excludes_13_3_6
    · exact excludes_13_3_7
    · exact excludes_13_3_8
    · exact excludes_13_3_9
    · exact excludes_13_3_10
    · exact excludes_13_3_11
    · exact excludes_13_3_12
  · interval_cases b
    · exact excludes_13_4_4
    · exact excludes_13_4_5
    · exact excludes_13_4_6
    · exact excludes_13_4_7
    · exact excludes_13_4_8
    · exact excludes_13_4_9
    · exact excludes_13_4_10
    · exact excludes_13_4_11
    · exact excludes_13_4_12
  · interval_cases b
    · exact excludes_13_5_5
    · exact excludes_13_5_6
    · exact excludes_13_5_7
    · exact excludes_13_5_8
    · exact excludes_13_5_9
    · exact excludes_13_5_10
    · exact excludes_13_5_11
    · exact excludes_13_5_12
  · interval_cases b
    · exact excludes_13_6_6
    · exact excludes_13_6_7
    · exact excludes_13_6_8
    · exact excludes_13_6_9
    · exact excludes_13_6_10
    · exact excludes_13_6_11
    · exact excludes_13_6_12
  · interval_cases b
    · exact excludes_13_7_7
    · exact excludes_13_7_8
    · exact excludes_13_7_9
    · exact excludes_13_7_10
    · exact excludes_13_7_11
    · exact excludes_13_7_12
  · interval_cases b
    · exact excludes_13_8_8
    · exact excludes_13_8_9
    · exact excludes_13_8_10
    · exact excludes_13_8_11
    · exact excludes_13_8_12
  · interval_cases b
    · exact excludes_13_9_9
    · exact excludes_13_9_10
    · exact excludes_13_9_11
    · exact excludes_13_9_12
  · interval_cases b
    · exact excludes_13_10_10
    · exact excludes_13_10_11
    · exact excludes_13_10_12
  · interval_cases b
    · exact excludes_13_11_11
    · exact excludes_13_11_12
  · interval_cases b
    · exact excludes_13_12_12

#print axioms domains_exhausted
end Erdos142DomainProof.P13Lotes
