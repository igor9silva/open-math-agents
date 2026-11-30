import TabelasDePalavrasCanonicas
import FlorestaM32G001D
import FlorestaM32G002D
import FlorestaM32G003D
import FlorestaM32G004D
namespace Erdos142CheckedPages
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def g25 : Exclusion 31 18 18 25 := (Exclusion.merge (Exclusion.merge FlorestaM32G001D.guard FlorestaM32G002D.guard) (Exclusion.merge FlorestaM32G003D.guard FlorestaM32G004D.guard))
theorem coverage25 : bitmap10 25 &&& g25.mask=bitmap10 25 := by decide +kernel
#print axioms coverage25
end Erdos142CheckedPages
