import CincoVinteTresL4P0
import CincoVinteTresL8P6
import CincoVinteTresL8P7
import CincoVinteTresL8P8
import CincoVinteTresL8P9

namespace Erdos142Five23
open Erdos142MissingSites
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem h2097288 : needs 5 23 7 2097288 := by
  apply divide (1,4) (by decide)
  intro i; fin_cases i
  · exact h2097290
  · exact h2097320
  · exact h2097800
  · exact h2105480
  · exact h2228360

theorem h2097296 : needs 5 23 7 2097296 := by
  apply divide (3,5) (by decide)
  intro i; fin_cases i
  · exact h2097304
  · exact h2097552
  · exact h2105488
  · exact h2359440
  · exact h10485904

theorem h2097312 : needs 5 23 7 2097312 := by
  apply divide (3,5) (by decide)
  intro i; fin_cases i
  · exact h2097320
  · exact h2097568
  · exact h2105504
  · exact h2359456
  · exact h10485920

theorem h2097412 : needs 5 23 7 2097412 := by
  apply divide (1,2) (by decide)
  intro i; fin_cases i
  · exact h2097414
  · exact h2097420
  · exact h2097444
  · exact h2097540
  · exact h2097924

theorem h2105348 : needs 5 23 7 2105348 := by
  apply divide (11,3) (by decide)
  intro i; fin_cases i
  · exact h2107396
  · exact h2121732
  · exact h2236420
  · exact h3153924
  · exact h10493956

theorem h2105376 : needs 5 23 7 2105376 := by
  apply divide (2,5) (by decide)
  intro i; fin_cases i
  · exact h2105380
  · exact h2105504
  · exact h2109472
  · exact h2236448
  · exact h6299680

theorem h2228232 : needs 5 23 7 2228232 := by
  apply divide (1,3) (by decide)
  intro i; fin_cases i
  · exact h2228234
  · exact h2228248
  · exact h2228360
  · exact h2229256
  · exact h2236424

theorem h2359300 : needs 5 23 7 2359300 := by
  apply divide (1,2) (by decide)
  intro i; fin_cases i
  · exact h2359302
  · exact h2359308
  · exact h2359332
  · exact h2359428
  · exact h2359812

theorem h4194322 : needs 5 23 7 4194322 := by
  apply divide (3,5) (by decide)
  intro i; fin_cases i
  · exact h4194330
  · exact h4194578
  · exact h4202514
  · exact h4456466
  · exact h12582930

theorem h4194338 : needs 5 23 7 4194338 := by
  apply divide (3,5) (by decide)
  intro i; fin_cases i
  · exact h4194346
  · exact h4194594
  · exact h4202530
  · exact h4456482
  · exact h12582946

theorem h4194352 : needs 5 23 7 4194352 := by
  apply divide (1,5) (by decide)
  intro i; fin_cases i
  · exact h4194354
  · exact h4194416
  · exact h4196400
  · exact h4259888
  · exact h6291504

theorem h4194376 : needs 5 23 7 4194376 := by
  apply divide (1,4) (by decide)
  intro i; fin_cases i
  · exact h4194378
  · exact h4194408
  · exact h4194888
  · exact h4202568
  · exact h4325448

theorem h4259848 : needs 5 23 7 4259848 := by
  apply divide (1,3) (by decide)
  intro i; fin_cases i
  · exact h4259850
  · exact h4259864
  · exact h4259976
  · exact h4260872
  · exact h4268040

theorem h4456450 : needs 5 23 7 4456450 := by
  apply divide (2,1) (by decide)
  intro i; fin_cases i
  · exact h4456454
  · exact h4456458
  · exact h4456466
  · exact h4456482
  · exact h4456514

end Erdos142Five23
