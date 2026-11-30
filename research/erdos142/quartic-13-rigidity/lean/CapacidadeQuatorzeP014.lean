import CatalogoDeQuatorze101
import BlocoQuatorzeP014B00
import BlocoQuatorzeP014B01
import BlocoQuatorzeP014B02
import BlocoQuatorzeP014B03
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage14 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 14) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact QuatorzeQ3730861.bound A safe h
  · exact QuatorzeQ3762607.bound A safe h
  · exact QuatorzeQ3799449.bound A safe h
  · exact QuatorzeQ3849373.bound A safe h
  · exact QuatorzeQ3864985.bound A safe h
  · exact QuatorzeQ3877295.bound A safe h
  · exact QuatorzeQ3877679.bound A safe h
  · exact QuatorzeQ3881771.bound A safe h
  · exact QuatorzeQ3885871.bound A safe h
  · exact QuatorzeQ3889455.bound A safe h
  · exact QuatorzeQ3889963.bound A safe h
  · exact QuatorzeQ3893551.bound A safe h
  · exact QuatorzeQ3893647.bound A safe h
  · exact QuatorzeQ3894055.bound A safe h
  · exact QuatorzeQ3894117.bound A safe h
  · exact QuatorzeQ3897643.bound A safe h
  · exact QuatorzeQ3897753.bound A safe h
  · exact QuatorzeQ3905949.bound A safe h
  · exact QuatorzeQ3910045.bound A safe h
  · exact QuatorzeQ3914137.bound A safe h
  · exact QuatorzeQ3922329.bound A safe h
  · exact QuatorzeQ3926425.bound A safe h
  · exact QuatorzeQ3930521.bound A safe h
#print axioms capPage14
end Erdos142PackedCatalog
