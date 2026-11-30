import ConverteCotasQuadraticas
import FlorestaM30G002CotaQ25
namespace CotaQ25
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareCaps Erdos142SquareExamples
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
private def guard : Exclusion 29 24 18 2 := FlorestaM30G002CotaQ25.guard
private theorem cover : Erdos142DenseThirteen.required 2 &&& guard.mask = Erdos142DenseThirteen.required 2 := by decide +kernel
theorem page2 : ∃ g : Exclusion 29 24 18 2, Erdos142DenseThirteen.required 2 &&& g.mask = Erdos142DenseThirteen.required 2 := ⟨guard, cover⟩
#print axioms page2
end CotaQ25
