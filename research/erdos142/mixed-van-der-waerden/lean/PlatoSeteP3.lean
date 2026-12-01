import PassosDaVarredura

namespace Erdos142PlatoSete
open Erdos142HoleScan
set_option maxRecDepth 45000
set_option maxHeartbeats 15000000

theorem node8_5_5_56 : search 7 45 (rows 7 8 38) 8 5 5 56 = false := by decide +kernel

theorem node8_2_7_4 : search 7 45 (rows 7 8 38) 8 2 7 4 = false := by decide +kernel

theorem node8_7_6_132 : search 7 45 (rows 7 8 38) 8 7 6 132 = false := by decide +kernel

theorem node8_6_6_68 : search 7 45 (rows 7 8 38) 8 6 6 68 = false := by decide +kernel

theorem node8_7_5_196 : search 7 45 (rows 7 8 38) 8 7 5 196 = false := by decide +kernel

theorem node8_5_6_36 : search 7 45 (rows 7 8 38) 8 5 6 36 = false := by decide +kernel

theorem node8_7_5_164 : search 7 45 (rows 7 8 38) 8 7 5 164 = false := by decide +kernel

theorem node8_6_5_100 : search 7 45 (rows 7 8 38) 8 6 5 100 = false := by decide +kernel

end Erdos142PlatoSete
