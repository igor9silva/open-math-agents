import CincoVinteTresL1P0

namespace Erdos142Five23
open Erdos142MissingSites
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem h0 : needs 5 23 7 0 := by
  apply divide (1,1) (by decide)
  intro i; fin_cases i
  · exact h2
  · exact h4
  · exact h8
  · exact h16
  · exact h32

end Erdos142Five23
