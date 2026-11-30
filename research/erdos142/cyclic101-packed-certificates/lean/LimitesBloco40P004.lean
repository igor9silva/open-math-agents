import TabelasDePalavrasCanonicas
import FlorestaM40G011
import FlorestaM40G012
import FlorestaM40G013
import FlorestaM40G014
import FlorestaM40G015
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P4 : Exclusion 39 22 18 4 := (Exclusion.merge (Exclusion.merge FlorestaM40G011.guard FlorestaM40G012.guard) (Exclusion.merge FlorestaM40G013.guard (Exclusion.merge FlorestaM40G014.guard FlorestaM40G015.guard)))
theorem covers40P4 : bitmap12 4 &&& guard40P4.mask=bitmap12 4 := by decide +kernel
#print axioms covers40P4
end Erdos142FastCyclic
