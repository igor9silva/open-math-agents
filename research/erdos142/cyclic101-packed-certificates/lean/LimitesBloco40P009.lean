import TabelasDePalavrasCanonicas
import FlorestaM40G030
import FlorestaM40G031
import FlorestaM40G032
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P9 : Exclusion 39 22 18 9 := (Exclusion.merge FlorestaM40G030.guard (Exclusion.merge FlorestaM40G031.guard FlorestaM40G032.guard))
theorem covers40P9 : bitmap12 9 &&& guard40P9.mask=bitmap12 9 := by decide +kernel
#print axioms covers40P9
end Erdos142FastCyclic
