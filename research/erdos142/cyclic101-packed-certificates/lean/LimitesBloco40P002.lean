import TabelasDePalavrasCanonicas
import FlorestaM40G005
import FlorestaM40G006
import FlorestaM40G007
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P2 : Exclusion 39 22 18 2 := (Exclusion.merge FlorestaM40G005.guard (Exclusion.merge FlorestaM40G006.guard FlorestaM40G007.guard))
theorem covers40P2 : bitmap12 2 &&& guard40P2.mask=bitmap12 2 := by decide +kernel
#print axioms covers40P2
end Erdos142FastCyclic
