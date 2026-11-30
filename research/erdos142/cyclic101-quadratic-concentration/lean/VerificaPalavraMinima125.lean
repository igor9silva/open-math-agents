import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P125 : canonicalPage 18 7 125 [false,true,true]=bitmap10 125 := by decide +kernel
theorem tab12P125 : canonicalPage 18 7 125 [false,false,true]=bitmap12 125 := by decide +kernel
#print axioms tab12P125
end Erdos142QuarterAtlas
