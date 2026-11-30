import TabelasDePalavrasCanonicas
import FlorestaM40G043
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P15 : Exclusion 39 22 18 15 := FlorestaM40G043.guard
theorem covers40P15 : bitmap12 15 &&& guard40P15.mask=bitmap12 15 := by decide +kernel
#print axioms covers40P15
end Erdos142FastCyclic
