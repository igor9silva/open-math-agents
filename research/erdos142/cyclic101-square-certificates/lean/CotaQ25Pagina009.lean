import ConverteCotasQuadraticas
import FlorestaM30G014CotaQ25
import FlorestaM30G015CotaQ25
namespace CotaQ25
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareCaps Erdos142SquareExamples
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
private def guard : Exclusion 29 24 18 9 := (Exclusion.merge FlorestaM30G014CotaQ25.guard FlorestaM30G015CotaQ25.guard)
private theorem cover : Erdos142DenseThirteen.required 9 &&& guard.mask = Erdos142DenseThirteen.required 9 := by decide +kernel
theorem page9 : ∃ g : Exclusion 29 24 18 9, Erdos142DenseThirteen.required 9 &&& g.mask = Erdos142DenseThirteen.required 9 := ⟨guard, cover⟩
#print axioms page9
end CotaQ25
