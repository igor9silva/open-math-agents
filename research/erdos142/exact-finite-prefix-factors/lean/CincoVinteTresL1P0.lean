import CincoVinteTresL2P0

namespace Erdos142Five23
open Erdos142MissingSites
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem h2 : needs 5 23 7 2 := by
  apply divide (2,5) (by decide)
  intro i; fin_cases i
  · exact h6
  · exact h130
  · exact h4098
  · exact h131074
  · exact h4194306

theorem h4 : needs 5 23 7 4 := by
  apply divide (1,5) (by decide)
  intro i; fin_cases i
  · exact h6
  · exact h68
  · exact h2052
  · exact h65540
  · exact h2097156

theorem h8 : needs 5 23 7 8 := by
  apply divide (1,5) (by decide)
  intro i; fin_cases i
  · exact h10
  · exact h72
  · exact h2056
  · exact h65544
  · exact h2097160

theorem h16 : needs 5 23 7 16 := by
  apply divide (1,2) (by decide)
  intro i; fin_cases i
  · exact h18
  · exact h24
  · exact h48
  · exact h144
  · exact h528

theorem h32 : needs 5 23 7 32 := by
  apply divide (1,3) (by decide)
  intro i; fin_cases i
  · exact h34
  · exact h48
  · exact h160
  · exact h1056
  · exact h8224

end Erdos142Five23
