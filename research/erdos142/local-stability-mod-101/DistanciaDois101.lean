import TransfereDistancia101
import Local2Result

/-! Any cyclic 4-AP-free set with at least 32 elements must omit at least
3 elements of every member of the known 31-point affine family. -/
namespace Erdos142Distance2
open Finset Erdos142Reduction Erdos142Classes Erdos142ClassOrbits Erdos142DistanceTransfer
set_option maxRecDepth 20000
attribute [local irreducible] Erdos142ClassOrbits.family

theorem loss {D A : Finset G} (known : D∈family univ) (free : Free A) (large : 32≤A.card) :
    3≤(D \ A).card :=
  Erdos142DistanceTransfer.next (h:=2) (D:=D) (A:=A) known free large (loss_at_least_two known free large)
    (transfer (fun i A hA hD => Local2Result.stable i hA hD) known)

theorem intersection {D A : Finset G} (known : D∈family univ) (free : Free A) (large : 32≤A.card) :
    (A∩D).card≤28 := overlap (h:=3) (D:=D) (A:=A) known (loss known free large)

#print axioms intersection
end Erdos142Distance2
