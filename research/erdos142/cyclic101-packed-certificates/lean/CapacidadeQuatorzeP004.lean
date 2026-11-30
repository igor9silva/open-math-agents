import CatalogoDeQuatorze101
import BlocoQuatorzeP004B00
import BlocoQuatorzeP004B01
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage4 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 4) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact QuatorzeQ1223615.bound A safe h
  · exact QuatorzeQ1223647.bound A safe h
  · exact QuatorzeQ1223677.bound A safe h
  · exact QuatorzeQ1256383.bound A safe h
  · exact QuatorzeQ1280991.bound A safe h
  · exact QuatorzeQ1287103.bound A safe h
  · exact QuatorzeQ1289119.bound A safe h
  · exact QuatorzeQ1289167.bound A safe h
  · exact QuatorzeQ1295327.bound A safe h
  · exact QuatorzeQ1297359.bound A safe h
  · exact QuatorzeQ1297371.bound A safe h
  · exact QuatorzeQ1305039.bound A safe h
  · exact QuatorzeQ1305543.bound A safe h
#print axioms capPage4
end Erdos142PackedCatalog
