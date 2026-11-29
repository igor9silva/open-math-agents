import DistanciaDois101
import Local3Result

/-! Any cyclic 4-AP-free set with at least 32 elements must omit at least
4 elements of every member of the known 31-point affine family. -/
namespace Erdos142Distance3
open Finset Erdos142Reduction Erdos142Classes Erdos142ClassOrbits Erdos142DistanceTransfer
set_option maxRecDepth 20000
attribute [local irreducible] Erdos142ClassOrbits.family

theorem loss {D A : Finset G} (known : D∈family univ) (free : Free A) (large : 32≤A.card) :
    4≤(D \ A).card :=
  Erdos142DistanceTransfer.next (h:=3) (D:=D) (A:=A) known free large (Erdos142Distance2.loss known free large)
    (transfer (fun i A hA hD => Local3Result.stable i hA hD) known)

theorem intersection {D A : Finset G} (known : D∈family univ) (free : Free A) (large : 32≤A.card) :
    (A∩D).card≤27 := overlap (h:=4) (D:=D) (A:=A) known (loss known free large)

#print axioms intersection
end Erdos142Distance3
