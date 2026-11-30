import TabelasDePalavrasCanonicas
import FlorestaM40G040
import FlorestaM40G041
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P13 : Exclusion 39 22 18 13 := (Exclusion.merge FlorestaM40G040.guard FlorestaM40G041.guard)
theorem covers40P13 : bitmap12 13 &&& guard40P13.mask=bitmap12 13 := by decide +kernel
#print axioms covers40P13
end Erdos142FastCyclic
