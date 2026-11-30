import ConverteCotasQuadraticas
import FlorestaM30G019CotaQ25
import FlorestaM30G020CotaQ25
namespace CotaQ25
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareCaps Erdos142SquareExamples
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
private def guard : Exclusion 29 24 18 12 := (Exclusion.merge FlorestaM30G019CotaQ25.guard FlorestaM30G020CotaQ25.guard)
private theorem cover : Erdos142DenseThirteen.required 12 &&& guard.mask = Erdos142DenseThirteen.required 12 := by decide +kernel
theorem page12 : ∃ g : Exclusion 29 24 18 12, Erdos142DenseThirteen.required 12 &&& g.mask = Erdos142DenseThirteen.required 12 := ⟨guard, cover⟩
#print axioms page12
end CotaQ25
