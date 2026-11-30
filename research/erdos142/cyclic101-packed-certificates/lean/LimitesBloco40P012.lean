import TabelasDePalavrasCanonicas
import FlorestaM40G037
import FlorestaM40G038
import FlorestaM40G039
namespace Erdos142FastCyclic
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 3500000
def guard40P12 : Exclusion 39 22 18 12 := (Exclusion.merge FlorestaM40G037.guard (Exclusion.merge FlorestaM40G038.guard FlorestaM40G039.guard))
theorem covers40P12 : bitmap12 12 &&& guard40P12.mask=bitmap12 12 := by decide +kernel
#print axioms covers40P12
end Erdos142FastCyclic
