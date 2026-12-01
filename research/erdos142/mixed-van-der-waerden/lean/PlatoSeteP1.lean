import PassosDaVarredura

namespace Erdos142PlatoSete
open Erdos142HoleScan
set_option maxRecDepth 45000
set_option maxHeartbeats 15000000

theorem node8_7_6_144 : search 7 45 (rows 7 8 38) 8 7 6 144 = false := by decide +kernel

theorem node8_6_6_80 : search 7 45 (rows 7 8 38) 8 6 6 80 = false := by decide +kernel

theorem node8_7_5_208 : search 7 45 (rows 7 8 38) 8 7 5 208 = false := by decide +kernel

theorem node8_5_6_48 : search 7 45 (rows 7 8 38) 8 5 6 48 = false := by decide +kernel

theorem node8_7_5_176 : search 7 45 (rows 7 8 38) 8 7 5 176 = false := by decide +kernel

theorem node8_6_5_112 : search 7 45 (rows 7 8 38) 8 6 5 112 = false := by decide +kernel

theorem node8_3_7_8 : search 7 45 (rows 7 8 38) 8 3 7 8 = false := by decide +kernel

theorem node8_7_6_136 : search 7 45 (rows 7 8 38) 8 7 6 136 = false := by decide +kernel

end Erdos142PlatoSete
