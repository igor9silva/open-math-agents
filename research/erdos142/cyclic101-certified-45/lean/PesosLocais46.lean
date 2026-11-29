import ModeloLocal46
import DadosLocais46
import SaldosPorOrbitas

namespace Erdos142PolyCertificate46Data
open Erdos142Polynomial Erdos142BitSliced
set_option maxRecDepth 35000
set_option maxHeartbeats 24000000

def localWeights : Ledger := [(18,-19032),(17,-19032),(16,-19032),(15,-19032),(14,-19032),(13,-19032),(12,-19032),(11,-19032),(10,-19032),(9,-19032),(8,-19032),(7,-19032),(6,-19032),(5,-19032),(4,-19032),(3,-19032),(2,-9516),(1,67210),(0,32269)]
def modelWeights : Ledger := [(2,-3172),(3,-3172),(4,-3172),(5,-3172),(6,-3172),(7,-3172),(8,-3172),(9,-3172),(10,-6344),(11,-3172),(12,-3172),(13,-3172),(14,-3172),(15,-3172),(6,-3172),(7,-3172),(15,-3172),(6,-3172),(5,-3172),(16,-9516),(5,-3172),(4,-3172),(14,-3172),(15,-3172),(7,-3172),(8,-3172),(13,-3172),(12,-3172),(17,-3172),(3,-3172),(4,-3172),(14,-3172),(13,-3172),(8,-3172),(9,-3172),(18,-3172),(17,-3172),(12,-3172),(11,-3172),(18,-3172),(9,-3172),(10,-3172),(11,-3172),(18,-3172),(17,-3172),(3,-3172),(2,-3172),(3,-3172),(17,-3172),(18,-3172),(11,-3172),(10,-3172),(9,-3172),(18,-3172),(11,-3172),(12,-3172),(17,-3172),(18,-3172),(9,-3172),(8,-3172),(13,-3172),(14,-3172),(4,-3172),(3,-3172),(17,-3172),(12,-3172),(13,-3172),(8,-3172),(7,-3172),(15,-3172),(14,-3172),(4,-3172),(5,-3172),(16,-9516),(5,-3172),(6,-3172),(15,-3172),(7,-3172),(6,-3172),(15,-3172),(14,-3172),(13,-3172),(12,-3172),(11,-3172),(10,-6344),(9,-3172),(8,-3172),(7,-3172),(6,-3172),(5,-3172),(4,-3172),(3,-3172),(2,-3172),(1,67210),(0,32269)]
theorem local_weights : withoutZeros (polynomial.collect [])=localWeights := by decide +kernel
theorem model_weights : withoutZeros ((Erdos142PolyCertificate46.model tag).collect [])=modelWeights := by decide +kernel
theorem model_check : (Erdos142PolyCertificate46.model tag).valid rep 159=true := by decide +kernel
theorem weight_check : ∀ i<159, polynomial.weightAt i=(Erdos142PolyCertificate46.model tag).weightAt i :=
  weights_of_entries _ _ _ _ _ local_weights model_weights (by decide +kernel)
#print axioms weight_check
end Erdos142PolyCertificate46Data
