import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P3 : canonicalPage 18 7 3 [false,true,true]=bitmap10 3 := by decide +kernel
theorem tab12P3 : canonicalPage 18 7 3 [false,false,true]=bitmap12 3 := by decide +kernel
#print axioms tab12P3
end Erdos142QuarterAtlas
