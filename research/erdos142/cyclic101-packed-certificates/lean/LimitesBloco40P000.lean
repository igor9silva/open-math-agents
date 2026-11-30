import TabelasDePalavrasCanonicas
import FlorestaM40G000
import FlorestaM40G001
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P0 : Exclusion 39 22 18 0 := (Exclusion.merge FlorestaM40G000.guard FlorestaM40G001.guard)
theorem covers40P0 : bitmap12 0 &&& guard40P0.mask=bitmap12 0 := by decide +kernel
#print axioms covers40P0
end Erdos142FastCyclic
