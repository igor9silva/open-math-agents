import CatalogoDeQuatorze101
import BlocoQuatorzeP018B00
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage18 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 18) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h
  · exact QuatorzeQ4840283.bound A safe h
  · exact QuatorzeQ4901743.bound A safe h
  · exact QuatorzeQ4902703.bound A safe h
#print axioms capPage18
end Erdos142PackedCatalog
