import PassosDaVarredura

namespace Erdos142PlatoSete
open Erdos142HoleScan
set_option maxRecDepth 45000
set_option maxHeartbeats 15000000

theorem node8_4_6_18 : search 7 45 (rows 7 8 38) 8 4 6 18 = false := by decide +kernel

theorem node8_7_5_146 : search 7 45 (rows 7 8 38) 8 7 5 146 = false := by decide +kernel

theorem node8_6_5_82 : search 7 45 (rows 7 8 38) 8 6 5 82 = false := by decide +kernel

theorem node8_5_5_50 : search 7 45 (rows 7 8 38) 8 5 5 50 = false := by decide +kernel

theorem node8_3_6_10 : search 7 45 (rows 7 8 38) 8 3 6 10 = false := by decide +kernel

theorem node8_7_5_138 : search 7 45 (rows 7 8 38) 8 7 5 138 = false := by decide +kernel

theorem node8_6_5_74 : search 7 45 (rows 7 8 38) 8 6 5 74 = false := by decide +kernel

theorem node8_5_5_42 : search 7 45 (rows 7 8 38) 8 5 5 42 = false := by decide +kernel

end Erdos142PlatoSete
