import CatalogoDeQuatorze101
import BlocoQuatorzeP007B00
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage7 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 7) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h
  · exact QuatorzeQ1944983.bound A safe h
  · exact QuatorzeQ1963207.bound A safe h
  · exact QuatorzeQ2020559.bound A safe h
  · exact QuatorzeQ2063907.bound A safe h
#print axioms capPage7
end Erdos142PackedCatalog
