import OitoPalavrasAfins101
import CasoQuartico2845283

/-! Six explicit normalized fourth-power words detect membership in the union
of the sixteen catalogued affine orbits of four-term-free sets of size 31. -/
namespace Erdos142SixPatterns
open Finset Erdos142Reduction Erdos142ClassOrbits
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

theorem six_iff {A : Finset G} (safe : Free A) (large : 31≤A.card) :
    Hits six A ↔ A∈family univ := by
  apply six_if_one_root (A:=A) ?_ safe large
  intro B free big quota word
  change 18≤(Erdos142DenseHalves.half∩B).card at quota
  exact Erdos142Root2845283.in_family B free big quota word

#print axioms six_iff
end Erdos142SixPatterns
