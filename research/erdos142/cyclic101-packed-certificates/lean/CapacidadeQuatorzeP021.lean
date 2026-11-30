import CatalogoDeQuatorze101
import BlocoQuatorzeP021B00
import BlocoQuatorzeP021B01
import BlocoQuatorzeP021B02
import BlocoQuatorzeP021B03
import BlocoQuatorzeP021B04
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage21 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 21) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact QuatorzeQ5586739.bound A safe h
  · exact QuatorzeQ5594931.bound A safe h
  · exact QuatorzeQ5599027.bound A safe h
  · exact QuatorzeQ5601075.bound A safe h
  · exact QuatorzeQ5602099.bound A safe h
  · exact QuatorzeQ5602611.bound A safe h
  · exact QuatorzeQ5603123.bound A safe h
  · exact QuatorzeQ5659451.bound A safe h
  · exact QuatorzeQ5659483.bound A safe h
  · exact QuatorzeQ5667163.bound A safe h
  · exact QuatorzeQ5667635.bound A safe h
  · exact QuatorzeQ5667667.bound A safe h
  · exact QuatorzeQ5688123.bound A safe h
  · exact QuatorzeQ5690575.bound A safe h
  · exact QuatorzeQ5691083.bound A safe h
  · exact QuatorzeQ5691995.bound A safe h
  · exact QuatorzeQ5692211.bound A safe h
  · exact QuatorzeQ5716787.bound A safe h
  · exact QuatorzeQ5724979.bound A safe h
  · exact QuatorzeQ5729075.bound A safe h
  · exact QuatorzeQ5731123.bound A safe h
  · exact QuatorzeQ5733171.bound A safe h
  · exact QuatorzeQ5755699.bound A safe h
#print axioms capPage21
end Erdos142PackedCatalog
