import CatalogoDeQuatorze101
import QuatorzeQ175103
import BlocoQuatorzeP000B01
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage0 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 0) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h
  · exact QuatorzeQ175103.bound A safe h
  · exact QuatorzeQ231423.bound A safe h
#print axioms capPage0
end Erdos142PackedCatalog
