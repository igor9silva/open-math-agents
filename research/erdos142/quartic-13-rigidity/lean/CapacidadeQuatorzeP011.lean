import CatalogoDeQuatorze101
import BlocoQuatorzeP011B00
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage11 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 11) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h
  · exact QuatorzeQ3055005.bound A safe h
  · exact QuatorzeQ3090279.bound A safe h
  · exact QuatorzeQ3106407.bound A safe h
  · exact QuatorzeQ3120533.bound A safe h
  · exact QuatorzeQ3139173.bound A safe h
#print axioms capPage11
end Erdos142PackedCatalog
