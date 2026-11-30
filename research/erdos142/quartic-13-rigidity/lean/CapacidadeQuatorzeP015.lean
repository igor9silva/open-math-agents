import CatalogoDeQuatorze101
import BlocoQuatorzeP015B00
import BlocoQuatorzeP015B01
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage15 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 15) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h
  · exact QuatorzeQ3972509.bound A safe h
  · exact QuatorzeQ3976605.bound A safe h
  · exact QuatorzeQ3980445.bound A safe h
  · exact QuatorzeQ3980697.bound A safe h
  · exact QuatorzeQ4102557.bound A safe h
  · exact QuatorzeQ4103325.bound A safe h
  · exact QuatorzeQ4168085.bound A safe h
#print axioms capPage15
end Erdos142PackedCatalog
