import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P124 : canonicalPage 18 7 124 [false,true,true]=bitmap10 124 := by decide +kernel
theorem tab12P124 : canonicalPage 18 7 124 [false,false,true]=bitmap12 124 := by decide +kernel
#print axioms tab12P124
end Erdos142QuarterAtlas
