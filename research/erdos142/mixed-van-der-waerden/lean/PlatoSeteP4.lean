import PassosDaVarredura

namespace Erdos142PlatoSete
open Erdos142HoleScan
set_option maxRecDepth 45000
set_option maxHeartbeats 15000000

theorem node8_4_6_20 : search 7 45 (rows 7 8 38) 8 4 6 20 = false := by decide +kernel

theorem node8_7_5_148 : search 7 45 (rows 7 8 38) 8 7 5 148 = false := by decide +kernel

theorem node8_6_5_84 : search 7 45 (rows 7 8 38) 8 6 5 84 = false := by decide +kernel

theorem node8_5_5_52 : search 7 45 (rows 7 8 38) 8 5 5 52 = false := by decide +kernel

theorem node8_3_6_12 : search 7 45 (rows 7 8 38) 8 3 6 12 = false := by decide +kernel

theorem node8_7_5_140 : search 7 45 (rows 7 8 38) 8 7 5 140 = false := by decide +kernel

theorem node8_6_5_76 : search 7 45 (rows 7 8 38) 8 6 5 76 = false := by decide +kernel

theorem node8_5_5_44 : search 7 45 (rows 7 8 38) 8 5 5 44 = false := by decide +kernel

end Erdos142PlatoSete
