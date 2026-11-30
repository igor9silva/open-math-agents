import ConverteCotasQuadraticas
import FlorestaM30G006CotaQ25
import FlorestaM30G007CotaQ25
namespace CotaQ25
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareCaps Erdos142SquareExamples
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
private def guard : Exclusion 29 24 18 5 := (Exclusion.merge FlorestaM30G006CotaQ25.guard FlorestaM30G007CotaQ25.guard)
private theorem cover : Erdos142DenseThirteen.required 5 &&& guard.mask = Erdos142DenseThirteen.required 5 := by decide +kernel
theorem page5 : ∃ g : Exclusion 29 24 18 5, Erdos142DenseThirteen.required 5 &&& g.mask = Erdos142DenseThirteen.required 5 := ⟨guard, cover⟩
#print axioms page5
end CotaQ25
