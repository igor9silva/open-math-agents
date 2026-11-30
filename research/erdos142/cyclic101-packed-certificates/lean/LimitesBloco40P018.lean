import TabelasDePalavrasCanonicas
import FlorestaM40G044
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P18 : Exclusion 39 22 18 18 := FlorestaM40G044.guard
theorem covers40P18 : bitmap12 18 &&& guard40P18.mask=bitmap12 18 := by decide +kernel
#print axioms covers40P18
end Erdos142FastCyclic
