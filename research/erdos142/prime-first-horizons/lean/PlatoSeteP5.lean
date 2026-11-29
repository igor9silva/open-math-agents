import PassosDaVarredura

namespace Erdos142PlatoSete
open Erdos142HoleScan
set_option maxRecDepth 45000
set_option maxHeartbeats 15000000

theorem node8_4_5_28 : search 7 45 (rows 7 8 38) 8 4 5 28 = false := by decide +kernel

theorem node8_1_7_2 : search 7 45 (rows 7 8 38) 8 1 7 2 = false := by decide +kernel

theorem node8_7_6_130 : search 7 45 (rows 7 8 38) 8 7 6 130 = false := by decide +kernel

theorem node8_6_6_66 : search 7 45 (rows 7 8 38) 8 6 6 66 = false := by decide +kernel

theorem node8_7_5_194 : search 7 45 (rows 7 8 38) 8 7 5 194 = false := by decide +kernel

theorem node8_5_6_34 : search 7 45 (rows 7 8 38) 8 5 6 34 = false := by decide +kernel

theorem node8_7_5_162 : search 7 45 (rows 7 8 38) 8 7 5 162 = false := by decide +kernel

theorem node8_6_5_98 : search 7 45 (rows 7 8 38) 8 6 5 98 = false := by decide +kernel

end Erdos142PlatoSete
