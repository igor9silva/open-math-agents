import ConverteCotasQuadraticas
import FlorestaM30G029CotaQ25
namespace CotaQ25
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareCaps Erdos142SquareExamples
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
private def guard : Exclusion 29 24 18 25 := FlorestaM30G029CotaQ25.guard
private theorem cover : Erdos142DenseThirteen.required 25 &&& guard.mask = Erdos142DenseThirteen.required 25 := by decide +kernel
theorem page25 : ∃ g : Exclusion 29 24 18 25, Erdos142DenseThirteen.required 25 &&& g.mask = Erdos142DenseThirteen.required 25 := ⟨guard, cover⟩
#print axioms page25
end CotaQ25
