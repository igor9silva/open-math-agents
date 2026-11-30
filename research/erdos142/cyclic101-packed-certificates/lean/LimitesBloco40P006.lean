import TabelasDePalavrasCanonicas
import FlorestaM40G020
import FlorestaM40G021
import FlorestaM40G022
import FlorestaM40G023
import FlorestaM40G024
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P6 : Exclusion 39 22 18 6 := (Exclusion.merge (Exclusion.merge FlorestaM40G020.guard FlorestaM40G021.guard) (Exclusion.merge FlorestaM40G022.guard (Exclusion.merge FlorestaM40G023.guard FlorestaM40G024.guard)))
theorem covers40P6 : bitmap12 6 &&& guard40P6.mask=bitmap12 6 := by decide +kernel
#print axioms covers40P6
end Erdos142FastCyclic
