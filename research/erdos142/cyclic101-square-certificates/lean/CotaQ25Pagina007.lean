import ConverteCotasQuadraticas
import FlorestaM30G011CotaQ25
namespace CotaQ25
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareCaps Erdos142SquareExamples
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
private def guard : Exclusion 29 24 18 7 := FlorestaM30G011CotaQ25.guard
private theorem cover : Erdos142DenseThirteen.required 7 &&& guard.mask = Erdos142DenseThirteen.required 7 := by decide +kernel
theorem page7 : ∃ g : Exclusion 29 24 18 7, Erdos142DenseThirteen.required 7 &&& g.mask = Erdos142DenseThirteen.required 7 := ⟨guard, cover⟩
#print axioms page7
end CotaQ25
