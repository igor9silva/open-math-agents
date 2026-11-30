import TabelasDePalavrasCanonicas
import FlorestaM40G047
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P21 : Exclusion 39 22 18 21 := FlorestaM40G047.guard
theorem covers40P21 : bitmap12 21 &&& guard40P21.mask=bitmap12 21 := by decide +kernel
#print axioms covers40P21
end Erdos142FastCyclic
