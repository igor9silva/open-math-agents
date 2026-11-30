import CatalogoDeQuatorze101
import BlocoQuatorzeP013B00
import BlocoQuatorzeP013B01
import BlocoQuatorzeP013B02
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage13 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 13) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact QuatorzeQ3438073.bound A safe h
  · exact QuatorzeQ3438515.bound A safe h
  · exact QuatorzeQ3438547.bound A safe h
  · exact QuatorzeQ3439097.bound A safe h
  · exact QuatorzeQ3440057.bound A safe h
  · exact QuatorzeQ3503027.bound A safe h
  · exact QuatorzeQ3560411.bound A safe h
  · exact QuatorzeQ3561179.bound A safe h
  · exact QuatorzeQ3569979.bound A safe h
  · exact QuatorzeQ3570011.bound A safe h
  · exact QuatorzeQ3570041.bound A safe h
  · exact QuatorzeQ3633971.bound A safe h
  · exact QuatorzeQ3635507.bound A safe h
#print axioms capPage13
end Erdos142PackedCatalog
