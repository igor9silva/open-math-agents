import PassosDaVarredura

namespace Erdos142PlatoSete
open Erdos142HoleScan
set_option maxRecDepth 45000
set_option maxHeartbeats 15000000

theorem node8_4_5_26 : search 7 45 (rows 7 8 38) 8 4 5 26 = false := by decide +kernel

theorem node8_2_6_6 : search 7 45 (rows 7 8 38) 8 2 6 6 = false := by decide +kernel

theorem node8_7_5_134 : search 7 45 (rows 7 8 38) 8 7 5 134 = false := by decide +kernel

theorem node8_6_5_70 : search 7 45 (rows 7 8 38) 8 6 5 70 = false := by decide +kernel

theorem node8_5_5_38 : search 7 45 (rows 7 8 38) 8 5 5 38 = false := by decide +kernel

theorem node8_4_5_22 : search 7 45 (rows 7 8 38) 8 4 5 22 = false := by decide +kernel

end Erdos142PlatoSete
