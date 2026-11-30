import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P26 : canonicalPage 18 7 26 [false,true,true]=bitmap10 26 := by decide +kernel
theorem tab12P26 : canonicalPage 18 7 26 [false,false,true]=bitmap12 26 := by decide +kernel
#print axioms tab12P26
end Erdos142QuarterAtlas
