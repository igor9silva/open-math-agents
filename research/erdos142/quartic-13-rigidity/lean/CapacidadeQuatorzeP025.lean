import CatalogoDeQuatorze101
import BlocoQuatorzeP025B00
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage25 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 25) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h
  · exact QuatorzeQ6710903.bound A safe h
  · exact QuatorzeQ6711095.bound A safe h
  · exact QuatorzeQ6711127.bound A safe h
  · exact QuatorzeQ6711143.bound A safe h
  · exact QuatorzeQ6711157.bound A safe h
  · exact QuatorzeQ6711159.bound A safe h
  · exact QuatorzeQ6776629.bound A safe h
#print axioms capPage25
end Erdos142PackedCatalog
