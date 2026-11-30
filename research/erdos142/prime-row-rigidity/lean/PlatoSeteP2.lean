import PassosDaVarredura

namespace Erdos142PlatoSete
open Erdos142HoleScan
set_option maxRecDepth 45000
set_option maxHeartbeats 15000000

theorem node8_6_6_72 : search 7 45 (rows 7 8 38) 8 6 6 72 = false := by decide +kernel

theorem node8_7_5_200 : search 7 45 (rows 7 8 38) 8 7 5 200 = false := by decide +kernel

theorem node8_5_6_40 : search 7 45 (rows 7 8 38) 8 5 6 40 = false := by decide +kernel

theorem node8_7_5_168 : search 7 45 (rows 7 8 38) 8 7 5 168 = false := by decide +kernel

theorem node8_6_5_104 : search 7 45 (rows 7 8 38) 8 6 5 104 = false := by decide +kernel

theorem node8_4_6_24 : search 7 45 (rows 7 8 38) 8 4 6 24 = false := by decide +kernel

theorem node8_7_5_152 : search 7 45 (rows 7 8 38) 8 7 5 152 = false := by decide +kernel

theorem node8_6_5_88 : search 7 45 (rows 7 8 38) 8 6 5 88 = false := by decide +kernel

end Erdos142PlatoSete
