import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P108 : canonicalPage 18 7 108 [false,true,true]=bitmap10 108 := by decide +kernel
theorem tab12P108 : canonicalPage 18 7 108 [false,false,true]=bitmap12 108 := by decide +kernel
#print axioms tab12P108
end Erdos142QuarterAtlas
