import CertificadosOnzeLote0
import CertificadosOnzeLote1
import CertificadosOnzeLote2
import CertificadosOnzeLote3
import CertificadosOnzeLote4
import CertificadosOnzeLote5
import CertificadosOnzeLote6
import CertificadosOnzeLote7
import CertificadosOnzeLote8
import CertificadosOnzeLote9
import CertificadosOnzeLote10
import CertificadosOnzeLote11
import CertificadosOnzeLote12
import CertificadosOnzeLote13
import CertificadosOnzeLote14
import CertificadosOnzeLote15
import CertificadosOnzeLote16
import CertificadosOnzeLote17

/-! All 66 placements of the surplus holes at length 11. -/
namespace Erdos142DomainProof.P11
set_option maxHeartbeats 1500000

theorem domains_exhausted {a b : ℕ} (sorted : a ≤ b) (high : b < 11) :
    ¬survives 11 113 (rowFamily 11 10 a b) := by
  have firstBound : a < 11 := sorted.trans_lt high
  interval_cases a
  · interval_cases b <;> first
    | omega
    | exact case_0_0
    | exact case_0_1
    | exact case_0_2
    | exact case_0_3
    | exact case_0_4
    | exact case_0_5
    | exact case_0_6
    | exact case_0_7
    | exact case_0_8
    | exact case_0_9
    | exact case_0_10
  · interval_cases b <;> first
    | omega
    | exact case_1_1
    | exact case_1_2
    | exact case_1_3
    | exact case_1_4
    | exact case_1_5
    | exact case_1_6
    | exact case_1_7
    | exact case_1_8
    | exact case_1_9
    | exact case_1_10
  · interval_cases b <;> first
    | omega
    | exact case_2_2
    | exact case_2_3
    | exact case_2_4
    | exact case_2_5
    | exact case_2_6
    | exact case_2_7
    | exact case_2_8
    | exact case_2_9
    | exact case_2_10
  · interval_cases b <;> first
    | omega
    | exact case_3_3
    | exact case_3_4
    | exact case_3_5
    | exact case_3_6
    | exact case_3_7
    | exact case_3_8
    | exact case_3_9
    | exact case_3_10
  · interval_cases b <;> first
    | omega
    | exact case_4_4
    | exact case_4_5
    | exact case_4_6
    | exact case_4_7
    | exact case_4_8
    | exact case_4_9
    | exact case_4_10
  · interval_cases b <;> first
    | omega
    | exact case_5_5
    | exact case_5_6
    | exact case_5_7
    | exact case_5_8
    | exact case_5_9
    | exact case_5_10
  · interval_cases b <;> first
    | omega
    | exact case_6_6
    | exact case_6_7
    | exact case_6_8
    | exact case_6_9
    | exact case_6_10
  · interval_cases b <;> first
    | omega
    | exact case_7_7
    | exact case_7_8
    | exact case_7_9
    | exact case_7_10
  · interval_cases b <;> first
    | omega
    | exact case_8_8
    | exact case_8_9
    | exact case_8_10
  · interval_cases b <;> first
    | omega
    | exact case_9_9
    | exact case_9_10
  · interval_cases b <;> first
    | omega
    | exact case_10_10

#print axioms domains_exhausted
end Erdos142DomainProof.P11
