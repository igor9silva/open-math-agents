import ConverteCotasQuadraticas
import FlorestaM30G008CotaQ25
import FlorestaM30G009CotaQ25
import FlorestaM30G010CotaQ25
namespace CotaQ25
open Finset Erdos142Packed Erdos142QuarterForest Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareCaps Erdos142SquareExamples
set_option maxRecDepth 250000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000
private def guard : Exclusion 29 24 18 6 := (Exclusion.merge FlorestaM30G008CotaQ25.guard (Exclusion.merge FlorestaM30G009CotaQ25.guard FlorestaM30G010CotaQ25.guard))
private theorem cover : Erdos142DenseThirteen.required 6 &&& guard.mask = Erdos142DenseThirteen.required 6 := by decide +kernel
theorem page6 : ∃ g : Exclusion 29 24 18 6, Erdos142DenseThirteen.required 6 &&& g.mask = Erdos142DenseThirteen.required 6 := ⟨guard, cover⟩
#print axioms page6
end CotaQ25
