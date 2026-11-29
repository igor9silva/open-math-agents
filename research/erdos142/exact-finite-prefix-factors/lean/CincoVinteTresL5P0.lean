import CincoVinteTresL8P2
import CincoVinteTresL8P3
import CincoVinteTresL8P4
import CincoVinteTresL8P5
import CincoVinteTresL8P6
import CincoVinteTresL8P7
import CincoVinteTresL8P8
import CincoVinteTresL8P9

namespace Erdos142Five23
open Erdos142MissingSites
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem h17048 : needs 5 23 7 17048 := by
  apply divide (1,5) (by decide)
  intro i; fin_cases i
  · exact h17050
  · exact h17112
  · exact h19096
  · exact h82584
  · exact h2114200

theorem h19088 : needs 5 23 7 19088 := by
  apply divide (3,5) (by decide)
  intro i; fin_cases i
  · exact h19096
  · exact h19344
  · exact h27280
  · exact h281232
  · exact h8407696

theorem h25232 : needs 5 23 7 25232 := by
  apply divide (1,5) (by decide)
  intro i; fin_cases i
  · exact h25234
  · exact h25296
  · exact h27280
  · exact h90768
  · exact h2122384

theorem h27152 : needs 5 23 7 27152 := by
  apply divide (2,5) (by decide)
  intro i; fin_cases i
  · exact h27156
  · exact h27280
  · exact h31248
  · exact h158224
  · exact h4221456

theorem h36128 : needs 5 23 7 36128 := by
  apply divide (2,5) (by decide)
  intro i; fin_cases i
  · exact h36132
  · exact h36256
  · exact h40224
  · exact h167200
  · exact h4230432

theorem h38176 : needs 5 23 7 38176 := by
  apply divide (1,5) (by decide)
  intro i; fin_cases i
  · exact h38178
  · exact h38240
  · exact h40224
  · exact h103712
  · exact h2135328

theorem h39968 : needs 5 23 7 39968 := by
  apply divide (3,5) (by decide)
  intro i; fin_cases i
  · exact h39976
  · exact h40224
  · exact h48160
  · exact h302112
  · exact h8428576

theorem h78880 : needs 5 23 7 78880 := by
  apply divide (3,4) (by decide)
  intro i; fin_cases i
  · exact h78888
  · exact h79008
  · exact h80928
  · exact h111648
  · exact h603168

theorem h82456 : needs 5 23 7 82456 := by
  apply divide (2,5) (by decide)
  intro i; fin_cases i
  · exact h82460
  · exact h82584
  · exact h86552
  · exact h213528
  · exact h4276760

theorem h82576 : needs 5 23 7 82576 := by
  apply divide (3,5) (by decide)
  intro i; fin_cases i
  · exact h82584
  · exact h82832
  · exact h90768
  · exact h344720
  · exact h8471184

theorem h99616 : needs 5 23 7 99616 := by
  apply divide (2,5) (by decide)
  intro i; fin_cases i
  · exact h99620
  · exact h99744
  · exact h103712
  · exact h230688
  · exact h4293920

theorem h165152 : needs 5 23 7 165152 := by
  apply divide (1,5) (by decide)
  intro i; fin_cases i
  · exact h165154
  · exact h165216
  · exact h167200
  · exact h230688
  · exact h2262304

theorem h230432 : needs 5 23 7 230432 := by
  apply divide (3,5) (by decide)
  intro i; fin_cases i
  · exact h230440
  · exact h230688
  · exact h238624
  · exact h492576
  · exact h8619040

theorem h2364448 : needs 5 23 7 2364448 := by
  apply divide (3,4) (by decide)
  intro i; fin_cases i
  · exact h2364456
  · exact h2364576
  · exact h2366496
  · exact h2397216
  · exact h2888736

end Erdos142Five23
