import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P43 : canonicalPage 18 7 43 [false,true,true]=bitmap10 43 := by decide +kernel
theorem tab12P43 : canonicalPage 18 7 43 [false,false,true]=bitmap12 43 := by decide +kernel
#print axioms tab12P43
end Erdos142QuarterAtlas
