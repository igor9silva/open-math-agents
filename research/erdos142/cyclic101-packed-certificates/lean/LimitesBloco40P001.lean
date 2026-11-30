import TabelasDePalavrasCanonicas
import FlorestaM40G002
import FlorestaM40G003
import FlorestaM40G004
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P1 : Exclusion 39 22 18 1 := (Exclusion.merge FlorestaM40G002.guard (Exclusion.merge FlorestaM40G003.guard FlorestaM40G004.guard))
theorem covers40P1 : bitmap12 1 &&& guard40P1.mask=bitmap12 1 := by decide +kernel
#print axioms covers40P1
end Erdos142FastCyclic
