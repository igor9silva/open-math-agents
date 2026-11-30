import CatalogoDeQuatorze101
import BlocoQuatorzeP022B00
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage22 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 22) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  exact QuatorzeQ5983085.bound A safe here_
#print axioms capPage22
end Erdos142PackedCatalog
