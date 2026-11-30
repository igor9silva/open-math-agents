import TabelasDePalavrasCanonicas
import FlorestaM40G008
import FlorestaM40G009
import FlorestaM40G010
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P3 : Exclusion 39 22 18 3 := (Exclusion.merge FlorestaM40G008.guard (Exclusion.merge FlorestaM40G009.guard FlorestaM40G010.guard))
theorem covers40P3 : bitmap12 3 &&& guard40P3.mask=bitmap12 3 := by decide +kernel
#print axioms covers40P3
end Erdos142FastCyclic
