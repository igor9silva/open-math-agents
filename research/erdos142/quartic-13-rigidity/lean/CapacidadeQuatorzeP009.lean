import CatalogoDeQuatorze101
import BlocoQuatorzeP009B00
import BlocoQuatorzeP009B01
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage9 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 9) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact QuatorzeQ2381819.bound A safe h
  · exact QuatorzeQ2390003.bound A safe h
  · exact QuatorzeQ2447347.bound A safe h
  · exact QuatorzeQ2451383.bound A safe h
  · exact QuatorzeQ2455475.bound A safe h
  · exact QuatorzeQ2455523.bound A safe h
  · exact QuatorzeQ2508671.bound A safe h
  · exact QuatorzeQ2512255.bound A safe h
  · exact QuatorzeQ2512763.bound A safe h
  · exact QuatorzeQ2512859.bound A safe h
  · exact QuatorzeQ2516855.bound A safe h
  · exact QuatorzeQ2520947.bound A safe h
  · exact QuatorzeQ2521467.bound A safe h
  · exact QuatorzeQ2574199.bound A safe h
  · exact QuatorzeQ2582327.bound A safe h
  · exact QuatorzeQ2582375.bound A safe h
  · exact QuatorzeQ2586419.bound A safe h
  · exact QuatorzeQ2587955.bound A safe h
#print axioms capPage9
end Erdos142PackedCatalog
