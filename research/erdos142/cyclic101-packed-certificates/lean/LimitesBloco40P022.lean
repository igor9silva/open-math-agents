import TabelasDePalavrasCanonicas
import FlorestaM40G048
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P22 : Exclusion 39 22 18 22 := FlorestaM40G048.guard
theorem covers40P22 : bitmap12 22 &&& guard40P22.mask=bitmap12 22 := by decide +kernel
#print axioms covers40P22
end Erdos142FastCyclic
