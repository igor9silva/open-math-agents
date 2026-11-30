import CatalogoDeQuatorze101
import BlocoQuatorzeP010B00
import QuatorzeQ2842411
import BlocoQuatorzeP010B02
import BlocoQuatorzeP010B03
import BlocoQuatorzeP010B04
import BlocoQuatorzeP010B05
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage10 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 10) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact QuatorzeQ2797469.bound A safe h
  · exact QuatorzeQ2797485.bound A safe h
  · exact QuatorzeQ2801561.bound A safe h
  · exact QuatorzeQ2838319.bound A safe h
  · exact QuatorzeQ2841903.bound A safe h
  · exact QuatorzeQ2842411.bound A safe h
  · exact QuatorzeQ2844519.bound A safe h
  · exact QuatorzeQ2845543.bound A safe h
  · exact QuatorzeQ2846503.bound A safe h
  · exact QuatorzeQ2850201.bound A safe h
  · exact QuatorzeQ2850595.bound A safe h
  · exact QuatorzeQ2858397.bound A safe h
  · exact QuatorzeQ2862493.bound A safe h
  · exact QuatorzeQ2862877.bound A safe h
  · exact QuatorzeQ2866333.bound A safe h
  · exact QuatorzeQ2866585.bound A safe h
  · exact QuatorzeQ2866969.bound A safe h
  · exact QuatorzeQ2874765.bound A safe h
  · exact QuatorzeQ2877285.bound A safe h
  · exact QuatorzeQ2878861.bound A safe h
  · exact QuatorzeQ2881945.bound A safe h
  · exact QuatorzeQ2882701.bound A safe h
#print axioms capPage10
end Erdos142PackedCatalog
