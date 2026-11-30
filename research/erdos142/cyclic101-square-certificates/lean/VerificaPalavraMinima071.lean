import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P71 : canonicalPage 18 7 71 [false,true,true]=bitmap10 71 := by decide +kernel
theorem tab12P71 : canonicalPage 18 7 71 [false,false,true]=bitmap12 71 := by decide +kernel
#print axioms tab12P71
end Erdos142QuarterAtlas
