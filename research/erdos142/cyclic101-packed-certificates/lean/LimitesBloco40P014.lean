import TabelasDePalavrasCanonicas
import FlorestaM40G042
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P14 : Exclusion 39 22 18 14 := FlorestaM40G042.guard
theorem covers40P14 : bitmap12 14 &&& guard40P14.mask=bitmap12 14 := by decide +kernel
#print axioms covers40P14
end Erdos142FastCyclic
