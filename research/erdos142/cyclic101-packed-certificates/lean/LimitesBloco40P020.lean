import TabelasDePalavrasCanonicas
import FlorestaM40G046
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P20 : Exclusion 39 22 18 20 := FlorestaM40G046.guard
theorem covers40P20 : bitmap12 20 &&& guard40P20.mask=bitmap12 20 := by decide +kernel
#print axioms covers40P20
end Erdos142FastCyclic
