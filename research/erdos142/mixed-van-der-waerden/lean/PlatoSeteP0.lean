import PassosDaVarredura

namespace Erdos142PlatoSete
open Erdos142HoleScan
set_option maxRecDepth 45000
set_option maxHeartbeats 15000000

theorem node8_7_7_128 : search 7 45 (rows 7 8 38) 8 7 7 128 = false := by decide +kernel

theorem node8_6_7_64 : search 7 45 (rows 7 8 38) 8 6 7 64 = false := by decide +kernel

theorem node8_7_6_192 : search 7 45 (rows 7 8 38) 8 7 6 192 = false := by decide +kernel

theorem node8_5_7_32 : search 7 45 (rows 7 8 38) 8 5 7 32 = false := by decide +kernel

theorem node8_7_6_160 : search 7 45 (rows 7 8 38) 8 7 6 160 = false := by decide +kernel

theorem node8_6_6_96 : search 7 45 (rows 7 8 38) 8 6 6 96 = false := by decide +kernel

theorem node8_7_5_224 : search 7 45 (rows 7 8 38) 8 7 5 224 = false := by decide +kernel

theorem node8_4_7_16 : search 7 45 (rows 7 8 38) 8 4 7 16 = false := by decide +kernel

end Erdos142PlatoSete
