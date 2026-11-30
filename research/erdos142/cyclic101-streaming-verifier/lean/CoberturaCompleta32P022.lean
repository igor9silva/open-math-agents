import TabelasDePalavrasCanonicas
import FlorestaM32G000D
namespace Erdos142CheckedPages
open Erdos142QuarterForest Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 3500000
def g22 : Exclusion 31 18 18 22 := FlorestaM32G000D.guard
theorem coverage22 : bitmap10 22 &&& g22.mask=bitmap10 22 := by decide +kernel
#print axioms coverage22
end Erdos142CheckedPages
