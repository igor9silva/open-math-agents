import ConverteCotasQuadraticas
import FlorestaM30G025CotaQ25
namespace CotaQ25
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareCaps Erdos142SquareExamples
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
private def guard : Exclusion 29 24 18 19 := FlorestaM30G025CotaQ25.guard
private theorem cover : Erdos142DenseThirteen.required 19 &&& guard.mask = Erdos142DenseThirteen.required 19 := by decide +kernel
theorem page19 : ∃ g : Exclusion 29 24 18 19, Erdos142DenseThirteen.required 19 &&& g.mask = Erdos142DenseThirteen.required 19 := ⟨guard, cover⟩
#print axioms page19
end CotaQ25
