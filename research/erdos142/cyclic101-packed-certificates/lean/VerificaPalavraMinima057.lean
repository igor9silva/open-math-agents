import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P57 : canonicalPage 18 7 57 [false,true,true]=bitmap10 57 := by decide +kernel
theorem tab12P57 : canonicalPage 18 7 57 [false,false,true]=bitmap12 57 := by decide +kernel
#print axioms tab12P57
end Erdos142QuarterAtlas
