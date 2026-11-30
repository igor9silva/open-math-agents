import TabelasDePalavrasCanonicas
import FlorestaM40G016
import FlorestaM40G017
import FlorestaM40G018
import FlorestaM40G019
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P5 : Exclusion 39 22 18 5 := (Exclusion.merge (Exclusion.merge FlorestaM40G016.guard FlorestaM40G017.guard) (Exclusion.merge FlorestaM40G018.guard FlorestaM40G019.guard))
theorem covers40P5 : bitmap12 5 &&& guard40P5.mask=bitmap12 5 := by decide +kernel
#print axioms covers40P5
end Erdos142FastCyclic
