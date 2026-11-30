import CatalogoDeQuatorze101
import BlocoQuatorzeP008B00
import BlocoQuatorzeP008B01
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage8 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 8) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h|h|h|h|h
  · exact QuatorzeQ2273213.bound A safe h
  · exact QuatorzeQ2304959.bound A safe h
  · exact QuatorzeQ2305975.bound A safe h
  · exact QuatorzeQ2305981.bound A safe h
  · exact QuatorzeQ2310073.bound A safe h
  · exact QuatorzeQ2312063.bound A safe h
  · exact QuatorzeQ2318139.bound A safe h
  · exact QuatorzeQ2326323.bound A safe h
  · exact QuatorzeQ2336701.bound A safe h
  · exact QuatorzeQ2338717.bound A safe h
  · exact QuatorzeQ2342809.bound A safe h
#print axioms capPage8
end Erdos142PackedCatalog
