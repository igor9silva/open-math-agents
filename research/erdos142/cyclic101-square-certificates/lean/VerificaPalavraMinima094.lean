import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P94 : canonicalPage 18 7 94 [false,true,true]=bitmap10 94 := by decide +kernel
theorem tab12P94 : canonicalPage 18 7 94 [false,false,true]=bitmap12 94 := by decide +kernel
#print axioms tab12P94
end Erdos142QuarterAtlas
