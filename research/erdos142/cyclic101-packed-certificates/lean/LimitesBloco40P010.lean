import TabelasDePalavrasCanonicas
import FlorestaM40G033
import FlorestaM40G034
import FlorestaM40G035
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P10 : Exclusion 39 22 18 10 := (Exclusion.merge FlorestaM40G033.guard (Exclusion.merge FlorestaM40G034.guard FlorestaM40G035.guard))
theorem covers40P10 : bitmap12 10 &&& guard40P10.mask=bitmap12 10 := by decide +kernel
#print axioms covers40P10
end Erdos142FastCyclic
