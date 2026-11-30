import TabelasDePalavrasCanonicas
import FlorestaM40G045
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P19 : Exclusion 39 22 18 19 := FlorestaM40G045.guard
theorem covers40P19 : bitmap12 19 &&& guard40P19.mask=bitmap12 19 := by decide +kernel
#print axioms covers40P19
end Erdos142FastCyclic
