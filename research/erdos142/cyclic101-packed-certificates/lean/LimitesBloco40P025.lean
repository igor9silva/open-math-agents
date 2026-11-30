import TabelasDePalavrasCanonicas
import FlorestaM40G049
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P25 : Exclusion 39 22 18 25 := FlorestaM40G049.guard
theorem covers40P25 : bitmap12 25 &&& guard40P25.mask=bitmap12 25 := by decide +kernel
#print axioms covers40P25
end Erdos142FastCyclic
