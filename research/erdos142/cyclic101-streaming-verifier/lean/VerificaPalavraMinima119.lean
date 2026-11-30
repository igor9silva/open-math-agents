import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P119 : canonicalPage 18 7 119 [false,true,true]=bitmap10 119 := by decide +kernel
theorem tab12P119 : canonicalPage 18 7 119 [false,false,true]=bitmap12 119 := by decide +kernel
#print axioms tab12P119
end Erdos142QuarterAtlas
