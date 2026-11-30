import ConverteCotasQuadraticas
import FlorestaM30G016CotaQ25
import FlorestaM30G017CotaQ25
namespace CotaQ25
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareCaps Erdos142SquareExamples
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
private def guard : Exclusion 29 24 18 10 := (Exclusion.merge FlorestaM30G016CotaQ25.guard FlorestaM30G017CotaQ25.guard)
private theorem cover : Erdos142DenseThirteen.required 10 &&& guard.mask = Erdos142DenseThirteen.required 10 := by decide +kernel
theorem page10 : ∃ g : Exclusion 29 24 18 10, Erdos142DenseThirteen.required 10 &&& g.mask = Erdos142DenseThirteen.required 10 := ⟨guard, cover⟩
#print axioms page10
end CotaQ25
