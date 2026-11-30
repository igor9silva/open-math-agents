import CatalogoDeQuatorze101
import BlocoQuatorzeP006B00
import BlocoQuatorzeP006B01
import BlocoQuatorzeP006B02
import BlocoQuatorzeP006B03
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage6 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 6) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact QuatorzeQ1660383.bound A safe h
  · exact QuatorzeQ1676767.bound A safe h
  · exact QuatorzeQ1692127.bound A safe h
  · exact QuatorzeQ1693135.bound A safe h
  · exact QuatorzeQ1697261.bound A safe h
  · exact QuatorzeQ1698255.bound A safe h
  · exact QuatorzeQ1763791.bound A safe h
  · exact QuatorzeQ1767897.bound A safe h
  · exact QuatorzeQ1796559.bound A safe h
  · exact QuatorzeQ1812943.bound A safe h
  · exact QuatorzeQ1817757.bound A safe h
  · exact QuatorzeQ1821135.bound A safe h
  · exact QuatorzeQ1827279.bound A safe h
  · exact QuatorzeQ1829071.bound A safe h
  · exact QuatorzeQ1829199.bound A safe h
  · exact QuatorzeQ1829263.bound A safe h
  · exact QuatorzeQ1829319.bound A safe h
  · exact QuatorzeQ1829323.bound A safe h
  · exact QuatorzeQ1829325.bound A safe h
  · exact QuatorzeQ1829327.bound A safe h
  · exact QuatorzeQ1833369.bound A safe h
  · exact QuatorzeQ1834125.bound A safe h
#print axioms capPage6
end Erdos142PackedCatalog
