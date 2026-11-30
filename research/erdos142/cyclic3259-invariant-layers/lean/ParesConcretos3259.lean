import VerificacaoRapidaDosPares3259

/-! Replay the 18 rows of the actual certificate in the ordinary Lean kernel. -/
namespace Erdos142OrbitPairs
open ThreeColourException ThreeColourException.FieldProgression
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem concrete_pairs : certificate=true := fast_certificate

/-- If the first layer contains the nonzero sixth powers, a nonzero point
in each remaining invariant layer must have distinct 181st powers,
and both points are themselves sixth powers. -/
theorem normalized_pair {S : F → C → Prop} (inv : Invariant S) (safe : LiftFree S)
    (base : ∀ z : F,z^543=1 → S z 0) {x y : F} (nx : x≠0) (ny : y≠0)
    (left : S x 1) (right : S y 2) : x^543=1 ∧ y^543=1 ∧ x^181≠y^181 :=
  pair_of_certificate concrete_pairs inv safe base nx ny left right

#print axioms normalized_pair
end Erdos142OrbitPairs
