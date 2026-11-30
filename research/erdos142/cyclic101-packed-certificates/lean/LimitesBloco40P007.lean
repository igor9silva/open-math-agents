import TabelasDePalavrasCanonicas
import FlorestaM40G025
import FlorestaM40G026
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P7 : Exclusion 39 22 18 7 := (Exclusion.merge FlorestaM40G025.guard FlorestaM40G026.guard)
theorem covers40P7 : bitmap12 7 &&& guard40P7.mask=bitmap12 7 := by decide +kernel
#print axioms covers40P7
end Erdos142FastCyclic
