import ModeloLocal45
import DadosLocais45
import SaldosPorOrbitas

namespace Erdos142PolyCertificate45Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000

def localWeights : Ledger := [(18,-19356),(17,-19356),(16,-19356),(15,-19356),(14,-19356),(13,-19356),(12,-19356),(11,-19356),(10,-19356),(9,-19356),(8,-19356),(7,-19356),(6,-19356),(5,-19356),(4,-19356),(3,-19356),(2,-9678),(1,64702),(0,32540)]
def modelWeights : Ledger := [(2,-3226),(3,-3226),(4,-3226),(5,-3226),(6,-3226),(7,-3226),(8,-3226),(9,-3226),(10,-6452),(11,-3226),(12,-3226),(13,-3226),(14,-3226),(15,-3226),(6,-3226),(7,-3226),(15,-3226),(6,-3226),(5,-3226),(16,-9678),(5,-3226),(4,-3226),(14,-3226),(15,-3226),(7,-3226),(8,-3226),(13,-3226),(12,-3226),(17,-3226),(3,-3226),(4,-3226),(14,-3226),(13,-3226),(8,-3226),(9,-3226),(18,-3226),(17,-3226),(12,-3226),(11,-3226),(18,-3226),(9,-3226),(10,-3226),(11,-3226),(18,-3226),(17,-3226),(3,-3226),(2,-3226),(3,-3226),(17,-3226),(18,-3226),(11,-3226),(10,-3226),(9,-3226),(18,-3226),(11,-3226),(12,-3226),(17,-3226),(18,-3226),(9,-3226),(8,-3226),(13,-3226),(14,-3226),(4,-3226),(3,-3226),(17,-3226),(12,-3226),(13,-3226),(8,-3226),(7,-3226),(15,-3226),(14,-3226),(4,-3226),(5,-3226),(16,-9678),(5,-3226),(6,-3226),(15,-3226),(7,-3226),(6,-3226),(15,-3226),(14,-3226),(13,-3226),(12,-3226),(11,-3226),(10,-6452),(9,-3226),(8,-3226),(7,-3226),(6,-3226),(5,-3226),(4,-3226),(3,-3226),(2,-3226),(1,64702),(0,32540)]
theorem local_weights : withoutZeros (polynomial.collect [])=localWeights := by decide +kernel
theorem model_weights : withoutZeros ((Erdos142PolyCertificate45.model tag).collect [])=modelWeights := by decide +kernel
theorem model_check : (Erdos142PolyCertificate45.model tag).valid rep 228=true := by decide +kernel
theorem weight_check : ∀ i<228, polynomial.weightAt i=(Erdos142PolyCertificate45.model tag).weightAt i :=
  weights_of_entries _ _ _ _ _ local_weights model_weights (by decide +kernel)
#print axioms weight_check
end Erdos142PolyCertificate45Data
