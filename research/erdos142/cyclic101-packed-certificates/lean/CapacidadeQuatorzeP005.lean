import CatalogoDeQuatorze101
import BlocoQuatorzeP005B00
import BlocoQuatorzeP005B01
import BlocoQuatorzeP005B02
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage5 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 5) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact QuatorzeQ1404851.bound A safe h
  · exact QuatorzeQ1406899.bound A safe h
  · exact QuatorzeQ1408819.bound A safe h
  · exact QuatorzeQ1408945.bound A safe h
  · exact QuatorzeQ1421207.bound A safe h
  · exact QuatorzeQ1423283.bound A safe h
  · exact QuatorzeQ1437575.bound A safe h
  · exact QuatorzeQ1438643.bound A safe h
  · exact QuatorzeQ1439651.bound A safe h
  · exact QuatorzeQ1506099.bound A safe h
  · exact QuatorzeQ1538867.bound A safe h
  · exact QuatorzeQ1539635.bound A safe h
  · exact QuatorzeQ1569587.bound A safe h
  · exact QuatorzeQ1571603.bound A safe h
#print axioms capPage5
end Erdos142PackedCatalog
