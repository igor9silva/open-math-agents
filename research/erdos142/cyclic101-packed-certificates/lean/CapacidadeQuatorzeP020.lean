import CatalogoDeQuatorze101
import BlocoQuatorzeP020B00
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage20 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 20) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h
  · exact QuatorzeQ5430107.bound A safe h
  · exact QuatorzeQ5454651.bound A safe h
  · exact QuatorzeQ5462843.bound A safe h
  · exact QuatorzeQ5471027.bound A safe h
  · exact QuatorzeQ5491547.bound A safe h
#print axioms capPage20
end Erdos142PackedCatalog
