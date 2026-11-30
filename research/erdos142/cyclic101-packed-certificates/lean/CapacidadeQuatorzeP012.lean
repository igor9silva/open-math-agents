import CatalogoDeQuatorze101
import BlocoQuatorzeP012B00
import BlocoQuatorzeP012B01
import BlocoQuatorzeP012B02
import BlocoQuatorzeP012B03
import BlocoQuatorzeP012B04
import BlocoQuatorzeP012B05
namespace Erdos142PackedCatalog
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142Reduction
set_option maxHeartbeats 0
set_option maxRecDepth 90000
set_option exponentiation.threshold 2000000
theorem capPage12 (A : Finset G) (safe : Free A) (here_ : quarterWord A∈rows 12) : A.card≤30 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at here_
  rcases here_ with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact QuatorzeQ3267545.bound A safe h
  · exact QuatorzeQ3292153.bound A safe h
  · exact QuatorzeQ3320701.bound A safe h
  · exact QuatorzeQ3320765.bound A safe h
  · exact QuatorzeQ3320825.bound A safe h
  · exact QuatorzeQ3321533.bound A safe h
  · exact QuatorzeQ3324889.bound A safe h
  · exact QuatorzeQ3333081.bound A safe h
  · exact QuatorzeQ3340761.bound A safe h
  · exact QuatorzeQ3351487.bound A safe h
  · exact QuatorzeQ3353023.bound A safe h
  · exact QuatorzeQ3353279.bound A safe h
  · exact QuatorzeQ3353407.bound A safe h
  · exact QuatorzeQ3353503.bound A safe h
  · exact QuatorzeQ3353519.bound A safe h
  · exact QuatorzeQ3353527.bound A safe h
  · exact QuatorzeQ3353531.bound A safe h
  · exact QuatorzeQ3353533.bound A safe h
  · exact QuatorzeQ3353535.bound A safe h
  · exact QuatorzeQ3355579.bound A safe h
  · exact QuatorzeQ3357499.bound A safe h
  · exact QuatorzeQ3357625.bound A safe h
  · exact QuatorzeQ3361755.bound A safe h
  · exact QuatorzeQ3365691.bound A safe h
  · exact QuatorzeQ3373371.bound A safe h
  · exact QuatorzeQ3373875.bound A safe h
  · exact QuatorzeQ3384253.bound A safe h
  · exact QuatorzeQ3386269.bound A safe h
  · exact QuatorzeQ3390361.bound A safe h
  · exact QuatorzeQ3394521.bound A safe h
  · exact QuatorzeQ3398553.bound A safe h
  · exact QuatorzeQ3406233.bound A safe h
#print axioms capPage12
end Erdos142PackedCatalog
