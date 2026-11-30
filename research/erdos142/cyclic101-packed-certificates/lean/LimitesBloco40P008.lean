import TabelasDePalavrasCanonicas
import FlorestaM40G027
import FlorestaM40G028
import FlorestaM40G029
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P8 : Exclusion 39 22 18 8 := (Exclusion.merge FlorestaM40G027.guard (Exclusion.merge FlorestaM40G028.guard FlorestaM40G029.guard))
theorem covers40P8 : bitmap12 8 &&& guard40P8.mask=bitmap12 8 := by decide +kernel
#print axioms covers40P8
end Erdos142FastCyclic
