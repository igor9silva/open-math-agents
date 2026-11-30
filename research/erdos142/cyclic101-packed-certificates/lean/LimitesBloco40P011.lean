import TabelasDePalavrasCanonicas
import FlorestaM40G036
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P11 : Exclusion 39 22 18 11 := FlorestaM40G036.guard
theorem covers40P11 : bitmap12 11 &&& guard40P11.mask=bitmap12 11 := by decide +kernel
#print axioms covers40P11
end Erdos142FastCyclic
