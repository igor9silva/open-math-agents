import PlatoSeteP0
import PlatoSeteP1
import PlatoSeteP2
import PlatoSeteP3
import PlatoSeteP4
import PlatoSeteP5
import PlatoSeteP6
import PlatoSeteP7

namespace Erdos142PlatoSete
open Erdos142HoleScan
set_option maxRecDepth 45000
set_option maxHeartbeats 15000000

private theorem node7_0_8_0 : search 7 45 (rows 7 7 39) 7 0 8 0 = false := by
  exact no_step (fun h => by revert h; decide +kernel) (fun _ => node8_7_7_128)

private theorem node7_6_7_64 : search 7 45 (rows 7 7 39) 7 6 7 64 = false := by
  exact no_step (fun _ => node8_6_7_64) (fun _ => node8_7_6_192)

private theorem node6_0_8_0 : search 7 45 (rows 7 6 40) 6 0 8 0 = false := by
  exact no_step (fun _ => node7_0_8_0) (fun _ => node7_6_7_64)

private theorem node7_5_7_32 : search 7 45 (rows 7 7 39) 7 5 7 32 = false := by
  exact no_step (fun _ => node8_5_7_32) (fun _ => node8_7_6_160)

private theorem node7_6_6_96 : search 7 45 (rows 7 7 39) 7 6 6 96 = false := by
  exact no_step (fun _ => node8_6_6_96) (fun _ => node8_7_5_224)

private theorem node6_5_7_32 : search 7 45 (rows 7 6 40) 6 5 7 32 = false := by
  exact no_step (fun _ => node7_5_7_32) (fun _ => node7_6_6_96)

private theorem node5_0_8_0 : search 7 45 (rows 7 5 41) 5 0 8 0 = false := by
  exact no_step (fun _ => node6_0_8_0) (fun _ => node6_5_7_32)

private theorem node7_4_7_16 : search 7 45 (rows 7 7 39) 7 4 7 16 = false := by
  exact no_step (fun _ => node8_4_7_16) (fun _ => node8_7_6_144)

private theorem node7_6_6_80 : search 7 45 (rows 7 7 39) 7 6 6 80 = false := by
  exact no_step (fun _ => node8_6_6_80) (fun _ => node8_7_5_208)

private theorem node6_4_7_16 : search 7 45 (rows 7 6 40) 6 4 7 16 = false := by
  exact no_step (fun _ => node7_4_7_16) (fun _ => node7_6_6_80)

private theorem node7_5_6_48 : search 7 45 (rows 7 7 39) 7 5 6 48 = false := by
  exact no_step (fun _ => node8_5_6_48) (fun _ => node8_7_5_176)

private theorem node8_7_4_240 : search 7 45 (rows 7 8 38) 8 7 4 240 = false := no_space (by decide)

private theorem node7_6_5_112 : search 7 45 (rows 7 7 39) 7 6 5 112 = false := by
  exact no_step (fun _ => node8_6_5_112) (fun _ => node8_7_4_240)

private theorem node6_5_6_48 : search 7 45 (rows 7 6 40) 6 5 6 48 = false := by
  exact no_step (fun _ => node7_5_6_48) (fun _ => node7_6_5_112)

private theorem node5_4_7_16 : search 7 45 (rows 7 5 41) 5 4 7 16 = false := by
  exact no_step (fun _ => node6_4_7_16) (fun _ => node6_5_6_48)

private theorem node4_0_8_0 : search 7 45 (rows 7 4 42) 4 0 8 0 = false := by
  exact no_step (fun _ => node5_0_8_0) (fun _ => node5_4_7_16)

private theorem node7_3_7_8 : search 7 45 (rows 7 7 39) 7 3 7 8 = false := by
  exact no_step (fun _ => node8_3_7_8) (fun _ => node8_7_6_136)

private theorem node7_6_6_72 : search 7 45 (rows 7 7 39) 7 6 6 72 = false := by
  exact no_step (fun _ => node8_6_6_72) (fun _ => node8_7_5_200)

private theorem node6_3_7_8 : search 7 45 (rows 7 6 40) 6 3 7 8 = false := by
  exact no_step (fun _ => node7_3_7_8) (fun _ => node7_6_6_72)

private theorem node7_5_6_40 : search 7 45 (rows 7 7 39) 7 5 6 40 = false := by
  exact no_step (fun _ => node8_5_6_40) (fun _ => node8_7_5_168)

private theorem node8_7_4_232 : search 7 45 (rows 7 8 38) 8 7 4 232 = false := no_space (by decide)

private theorem node7_6_5_104 : search 7 45 (rows 7 7 39) 7 6 5 104 = false := by
  exact no_step (fun _ => node8_6_5_104) (fun _ => node8_7_4_232)

private theorem node6_5_6_40 : search 7 45 (rows 7 6 40) 6 5 6 40 = false := by
  exact no_step (fun _ => node7_5_6_40) (fun _ => node7_6_5_104)

private theorem node5_3_7_8 : search 7 45 (rows 7 5 41) 5 3 7 8 = false := by
  exact no_step (fun _ => node6_3_7_8) (fun _ => node6_5_6_40)

private theorem node7_4_6_24 : search 7 45 (rows 7 7 39) 7 4 6 24 = false := by
  exact no_step (fun _ => node8_4_6_24) (fun _ => node8_7_5_152)

private theorem node8_7_4_216 : search 7 45 (rows 7 8 38) 8 7 4 216 = false := no_space (by decide)

private theorem node7_6_5_88 : search 7 45 (rows 7 7 39) 7 6 5 88 = false := by
  exact no_step (fun _ => node8_6_5_88) (fun _ => node8_7_4_216)

private theorem node6_4_6_24 : search 7 45 (rows 7 6 40) 6 4 6 24 = false := by
  exact no_step (fun _ => node7_4_6_24) (fun _ => node7_6_5_88)

private theorem node8_7_4_184 : search 7 45 (rows 7 8 38) 8 7 4 184 = false := no_space (by decide)

private theorem node7_5_5_56 : search 7 45 (rows 7 7 39) 7 5 5 56 = false := by
  exact no_step (fun _ => node8_5_5_56) (fun _ => node8_7_4_184)

private theorem node7_6_4_120 : search 7 45 (rows 7 7 39) 7 6 4 120 = false := no_space (by decide)

private theorem node6_5_5_56 : search 7 45 (rows 7 6 40) 6 5 5 56 = false := by
  exact no_step (fun _ => node7_5_5_56) (fun _ => node7_6_4_120)

private theorem node5_4_6_24 : search 7 45 (rows 7 5 41) 5 4 6 24 = false := by
  exact no_step (fun _ => node6_4_6_24) (fun _ => node6_5_5_56)

private theorem node4_3_7_8 : search 7 45 (rows 7 4 42) 4 3 7 8 = false := by
  exact no_step (fun _ => node5_3_7_8) (fun _ => node5_4_6_24)

private theorem node3_0_8_0 : search 7 45 (rows 7 3 43) 3 0 8 0 = false := by
  exact no_step (fun _ => node4_0_8_0) (fun _ => node4_3_7_8)

private theorem node7_2_7_4 : search 7 45 (rows 7 7 39) 7 2 7 4 = false := by
  exact no_step (fun _ => node8_2_7_4) (fun _ => node8_7_6_132)

private theorem node7_6_6_68 : search 7 45 (rows 7 7 39) 7 6 6 68 = false := by
  exact no_step (fun _ => node8_6_6_68) (fun _ => node8_7_5_196)

private theorem node6_2_7_4 : search 7 45 (rows 7 6 40) 6 2 7 4 = false := by
  exact no_step (fun _ => node7_2_7_4) (fun _ => node7_6_6_68)

private theorem node7_5_6_36 : search 7 45 (rows 7 7 39) 7 5 6 36 = false := by
  exact no_step (fun _ => node8_5_6_36) (fun _ => node8_7_5_164)

private theorem node8_7_4_228 : search 7 45 (rows 7 8 38) 8 7 4 228 = false := no_space (by decide)

private theorem node7_6_5_100 : search 7 45 (rows 7 7 39) 7 6 5 100 = false := by
  exact no_step (fun _ => node8_6_5_100) (fun _ => node8_7_4_228)

private theorem node6_5_6_36 : search 7 45 (rows 7 6 40) 6 5 6 36 = false := by
  exact no_step (fun _ => node7_5_6_36) (fun _ => node7_6_5_100)

private theorem node5_2_7_4 : search 7 45 (rows 7 5 41) 5 2 7 4 = false := by
  exact no_step (fun _ => node6_2_7_4) (fun _ => node6_5_6_36)

private theorem node7_4_6_20 : search 7 45 (rows 7 7 39) 7 4 6 20 = false := by
  exact no_step (fun _ => node8_4_6_20) (fun _ => node8_7_5_148)

private theorem node8_7_4_212 : search 7 45 (rows 7 8 38) 8 7 4 212 = false := no_space (by decide)

private theorem node7_6_5_84 : search 7 45 (rows 7 7 39) 7 6 5 84 = false := by
  exact no_step (fun _ => node8_6_5_84) (fun _ => node8_7_4_212)

private theorem node6_4_6_20 : search 7 45 (rows 7 6 40) 6 4 6 20 = false := by
  exact no_step (fun _ => node7_4_6_20) (fun _ => node7_6_5_84)

private theorem node8_7_4_180 : search 7 45 (rows 7 8 38) 8 7 4 180 = false := no_space (by decide)

private theorem node7_5_5_52 : search 7 45 (rows 7 7 39) 7 5 5 52 = false := by
  exact no_step (fun _ => node8_5_5_52) (fun _ => node8_7_4_180)

private theorem node7_6_4_116 : search 7 45 (rows 7 7 39) 7 6 4 116 = false := no_space (by decide)

private theorem node6_5_5_52 : search 7 45 (rows 7 6 40) 6 5 5 52 = false := by
  exact no_step (fun _ => node7_5_5_52) (fun _ => node7_6_4_116)

private theorem node5_4_6_20 : search 7 45 (rows 7 5 41) 5 4 6 20 = false := by
  exact no_step (fun _ => node6_4_6_20) (fun _ => node6_5_5_52)

private theorem node4_2_7_4 : search 7 45 (rows 7 4 42) 4 2 7 4 = false := by
  exact no_step (fun _ => node5_2_7_4) (fun _ => node5_4_6_20)

private theorem node7_3_6_12 : search 7 45 (rows 7 7 39) 7 3 6 12 = false := by
  exact no_step (fun _ => node8_3_6_12) (fun _ => node8_7_5_140)

private theorem node8_7_4_204 : search 7 45 (rows 7 8 38) 8 7 4 204 = false := no_space (by decide)

private theorem node7_6_5_76 : search 7 45 (rows 7 7 39) 7 6 5 76 = false := by
  exact no_step (fun _ => node8_6_5_76) (fun _ => node8_7_4_204)

private theorem node6_3_6_12 : search 7 45 (rows 7 6 40) 6 3 6 12 = false := by
  exact no_step (fun _ => node7_3_6_12) (fun _ => node7_6_5_76)

private theorem node8_7_4_172 : search 7 45 (rows 7 8 38) 8 7 4 172 = false := no_space (by decide)

private theorem node7_5_5_44 : search 7 45 (rows 7 7 39) 7 5 5 44 = false := by
  exact no_step (fun _ => node8_5_5_44) (fun _ => node8_7_4_172)

private theorem node7_6_4_108 : search 7 45 (rows 7 7 39) 7 6 4 108 = false := no_space (by decide)

private theorem node6_5_5_44 : search 7 45 (rows 7 6 40) 6 5 5 44 = false := by
  exact no_step (fun _ => node7_5_5_44) (fun _ => node7_6_4_108)

private theorem node5_3_6_12 : search 7 45 (rows 7 5 41) 5 3 6 12 = false := by
  exact no_step (fun _ => node6_3_6_12) (fun _ => node6_5_5_44)

private theorem node8_7_4_156 : search 7 45 (rows 7 8 38) 8 7 4 156 = false := no_space (by decide)

private theorem node7_4_5_28 : search 7 45 (rows 7 7 39) 7 4 5 28 = false := by
  exact no_step (fun _ => node8_4_5_28) (fun _ => node8_7_4_156)

private theorem node7_6_4_92 : search 7 45 (rows 7 7 39) 7 6 4 92 = false := no_space (by decide)

private theorem node6_4_5_28 : search 7 45 (rows 7 6 40) 6 4 5 28 = false := by
  exact no_step (fun _ => node7_4_5_28) (fun _ => node7_6_4_92)

private theorem node6_5_4_60 : search 7 45 (rows 7 6 40) 6 5 4 60 = false := no_space (by decide)

private theorem node5_4_5_28 : search 7 45 (rows 7 5 41) 5 4 5 28 = false := by
  exact no_step (fun _ => node6_4_5_28) (fun _ => node6_5_4_60)

private theorem node4_3_6_12 : search 7 45 (rows 7 4 42) 4 3 6 12 = false := by
  exact no_step (fun _ => node5_3_6_12) (fun _ => node5_4_5_28)

private theorem node3_2_7_4 : search 7 45 (rows 7 3 43) 3 2 7 4 = false := by
  exact no_step (fun _ => node4_2_7_4) (fun _ => node4_3_6_12)

private theorem node2_0_8_0 : search 7 45 (rows 7 2 44) 2 0 8 0 = false := by
  exact no_step (fun _ => node3_0_8_0) (fun _ => node3_2_7_4)

private theorem node7_1_7_2 : search 7 45 (rows 7 7 39) 7 1 7 2 = false := by
  exact no_step (fun _ => node8_1_7_2) (fun _ => node8_7_6_130)

private theorem node7_6_6_66 : search 7 45 (rows 7 7 39) 7 6 6 66 = false := by
  exact no_step (fun _ => node8_6_6_66) (fun _ => node8_7_5_194)

private theorem node6_1_7_2 : search 7 45 (rows 7 6 40) 6 1 7 2 = false := by
  exact no_step (fun _ => node7_1_7_2) (fun _ => node7_6_6_66)

private theorem node7_5_6_34 : search 7 45 (rows 7 7 39) 7 5 6 34 = false := by
  exact no_step (fun _ => node8_5_6_34) (fun _ => node8_7_5_162)

private theorem node8_7_4_226 : search 7 45 (rows 7 8 38) 8 7 4 226 = false := no_space (by decide)

private theorem node7_6_5_98 : search 7 45 (rows 7 7 39) 7 6 5 98 = false := by
  exact no_step (fun _ => node8_6_5_98) (fun _ => node8_7_4_226)

private theorem node6_5_6_34 : search 7 45 (rows 7 6 40) 6 5 6 34 = false := by
  exact no_step (fun _ => node7_5_6_34) (fun _ => node7_6_5_98)

private theorem node5_1_7_2 : search 7 45 (rows 7 5 41) 5 1 7 2 = false := by
  exact no_step (fun _ => node6_1_7_2) (fun _ => node6_5_6_34)

private theorem node7_4_6_18 : search 7 45 (rows 7 7 39) 7 4 6 18 = false := by
  exact no_step (fun _ => node8_4_6_18) (fun _ => node8_7_5_146)

private theorem node8_7_4_210 : search 7 45 (rows 7 8 38) 8 7 4 210 = false := no_space (by decide)

private theorem node7_6_5_82 : search 7 45 (rows 7 7 39) 7 6 5 82 = false := by
  exact no_step (fun _ => node8_6_5_82) (fun _ => node8_7_4_210)

private theorem node6_4_6_18 : search 7 45 (rows 7 6 40) 6 4 6 18 = false := by
  exact no_step (fun _ => node7_4_6_18) (fun _ => node7_6_5_82)

private theorem node8_7_4_178 : search 7 45 (rows 7 8 38) 8 7 4 178 = false := no_space (by decide)

private theorem node7_5_5_50 : search 7 45 (rows 7 7 39) 7 5 5 50 = false := by
  exact no_step (fun _ => node8_5_5_50) (fun _ => node8_7_4_178)

private theorem node7_6_4_114 : search 7 45 (rows 7 7 39) 7 6 4 114 = false := no_space (by decide)

private theorem node6_5_5_50 : search 7 45 (rows 7 6 40) 6 5 5 50 = false := by
  exact no_step (fun _ => node7_5_5_50) (fun _ => node7_6_4_114)

private theorem node5_4_6_18 : search 7 45 (rows 7 5 41) 5 4 6 18 = false := by
  exact no_step (fun _ => node6_4_6_18) (fun _ => node6_5_5_50)

private theorem node4_1_7_2 : search 7 45 (rows 7 4 42) 4 1 7 2 = false := by
  exact no_step (fun _ => node5_1_7_2) (fun _ => node5_4_6_18)

private theorem node7_3_6_10 : search 7 45 (rows 7 7 39) 7 3 6 10 = false := by
  exact no_step (fun _ => node8_3_6_10) (fun _ => node8_7_5_138)

private theorem node8_7_4_202 : search 7 45 (rows 7 8 38) 8 7 4 202 = false := no_space (by decide)

private theorem node7_6_5_74 : search 7 45 (rows 7 7 39) 7 6 5 74 = false := by
  exact no_step (fun _ => node8_6_5_74) (fun _ => node8_7_4_202)

private theorem node6_3_6_10 : search 7 45 (rows 7 6 40) 6 3 6 10 = false := by
  exact no_step (fun _ => node7_3_6_10) (fun _ => node7_6_5_74)

private theorem node8_7_4_170 : search 7 45 (rows 7 8 38) 8 7 4 170 = false := no_space (by decide)

private theorem node7_5_5_42 : search 7 45 (rows 7 7 39) 7 5 5 42 = false := by
  exact no_step (fun _ => node8_5_5_42) (fun _ => node8_7_4_170)

private theorem node7_6_4_106 : search 7 45 (rows 7 7 39) 7 6 4 106 = false := no_space (by decide)

private theorem node6_5_5_42 : search 7 45 (rows 7 6 40) 6 5 5 42 = false := by
  exact no_step (fun _ => node7_5_5_42) (fun _ => node7_6_4_106)

private theorem node5_3_6_10 : search 7 45 (rows 7 5 41) 5 3 6 10 = false := by
  exact no_step (fun _ => node6_3_6_10) (fun _ => node6_5_5_42)

private theorem node8_7_4_154 : search 7 45 (rows 7 8 38) 8 7 4 154 = false := no_space (by decide)

private theorem node7_4_5_26 : search 7 45 (rows 7 7 39) 7 4 5 26 = false := by
  exact no_step (fun _ => node8_4_5_26) (fun _ => node8_7_4_154)

private theorem node7_6_4_90 : search 7 45 (rows 7 7 39) 7 6 4 90 = false := no_space (by decide)

private theorem node6_4_5_26 : search 7 45 (rows 7 6 40) 6 4 5 26 = false := by
  exact no_step (fun _ => node7_4_5_26) (fun _ => node7_6_4_90)

private theorem node6_5_4_58 : search 7 45 (rows 7 6 40) 6 5 4 58 = false := no_space (by decide)

private theorem node5_4_5_26 : search 7 45 (rows 7 5 41) 5 4 5 26 = false := by
  exact no_step (fun _ => node6_4_5_26) (fun _ => node6_5_4_58)

private theorem node4_3_6_10 : search 7 45 (rows 7 4 42) 4 3 6 10 = false := by
  exact no_step (fun _ => node5_3_6_10) (fun _ => node5_4_5_26)

private theorem node3_1_7_2 : search 7 45 (rows 7 3 43) 3 1 7 2 = false := by
  exact no_step (fun _ => node4_1_7_2) (fun _ => node4_3_6_10)

private theorem node7_2_6_6 : search 7 45 (rows 7 7 39) 7 2 6 6 = false := by
  exact no_step (fun _ => node8_2_6_6) (fun _ => node8_7_5_134)

private theorem node8_7_4_198 : search 7 45 (rows 7 8 38) 8 7 4 198 = false := no_space (by decide)

private theorem node7_6_5_70 : search 7 45 (rows 7 7 39) 7 6 5 70 = false := by
  exact no_step (fun _ => node8_6_5_70) (fun _ => node8_7_4_198)

private theorem node6_2_6_6 : search 7 45 (rows 7 6 40) 6 2 6 6 = false := by
  exact no_step (fun _ => node7_2_6_6) (fun _ => node7_6_5_70)

private theorem node8_7_4_166 : search 7 45 (rows 7 8 38) 8 7 4 166 = false := no_space (by decide)

private theorem node7_5_5_38 : search 7 45 (rows 7 7 39) 7 5 5 38 = false := by
  exact no_step (fun _ => node8_5_5_38) (fun _ => node8_7_4_166)

private theorem node7_6_4_102 : search 7 45 (rows 7 7 39) 7 6 4 102 = false := no_space (by decide)

private theorem node6_5_5_38 : search 7 45 (rows 7 6 40) 6 5 5 38 = false := by
  exact no_step (fun _ => node7_5_5_38) (fun _ => node7_6_4_102)

private theorem node5_2_6_6 : search 7 45 (rows 7 5 41) 5 2 6 6 = false := by
  exact no_step (fun _ => node6_2_6_6) (fun _ => node6_5_5_38)

private theorem node8_7_4_150 : search 7 45 (rows 7 8 38) 8 7 4 150 = false := no_space (by decide)

private theorem node7_4_5_22 : search 7 45 (rows 7 7 39) 7 4 5 22 = false := by
  exact no_step (fun _ => node8_4_5_22) (fun _ => node8_7_4_150)

private theorem node7_6_4_86 : search 7 45 (rows 7 7 39) 7 6 4 86 = false := no_space (by decide)

private theorem node6_4_5_22 : search 7 45 (rows 7 6 40) 6 4 5 22 = false := by
  exact no_step (fun _ => node7_4_5_22) (fun _ => node7_6_4_86)

private theorem node6_5_4_54 : search 7 45 (rows 7 6 40) 6 5 4 54 = false := no_space (by decide)

private theorem node5_4_5_22 : search 7 45 (rows 7 5 41) 5 4 5 22 = false := by
  exact no_step (fun _ => node6_4_5_22) (fun _ => node6_5_4_54)

private theorem node4_2_6_6 : search 7 45 (rows 7 4 42) 4 2 6 6 = false := by
  exact no_step (fun _ => node5_2_6_6) (fun _ => node5_4_5_22)

private theorem node4_3_5_14 : search 7 45 (rows 7 4 42) 4 3 5 14 = false := no_space (by decide)

private theorem node3_2_6_6 : search 7 45 (rows 7 3 43) 3 2 6 6 = false := by
  exact no_step (fun _ => node4_2_6_6) (fun _ => node4_3_5_14)

private theorem node2_1_7_2 : search 7 45 (rows 7 2 44) 2 1 7 2 = false := by
  exact no_step (fun _ => node3_1_7_2) (fun _ => node3_2_6_6)

private theorem node1_0_8_0 : search 7 45 (rows 7 1 45) 1 0 8 0 = false := by
  exact no_step (fun _ => node2_0_8_0) (fun _ => node2_1_7_2)

theorem upper : Erdos142Seven.r 7 45 ≤ 36 :=
  upper_of_search (by decide) node1_0_8_0
#print axioms upper
end Erdos142PlatoSete
