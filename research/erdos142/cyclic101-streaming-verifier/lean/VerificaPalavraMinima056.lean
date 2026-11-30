import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P56 : canonicalPage 18 7 56 [false,true,true]=bitmap10 56 := by decide +kernel
theorem tab12P56 : canonicalPage 18 7 56 [false,false,true]=bitmap12 56 := by decide +kernel
#print axioms tab12P56
end Erdos142QuarterAtlas
