import CatalogoDeQuatorze101
import BlocoQuatorzeP019B00
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage19 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 19) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h
  · exact QuatorzeQ5032687.bound A safe h
  · exact QuatorzeQ5033647.bound A safe h
  · exact QuatorzeQ5163631.bound A safe h
  · exact QuatorzeQ5163727.bound A safe h
#print axioms capPage19
end Erdos142PackedCatalog
