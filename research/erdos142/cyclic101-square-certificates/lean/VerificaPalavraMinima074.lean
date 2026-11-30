import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P74 : canonicalPage 18 7 74 [false,true,true]=bitmap10 74 := by decide +kernel
theorem tab12P74 : canonicalPage 18 7 74 [false,false,true]=bitmap12 74 := by decide +kernel
#print axioms tab12P74
end Erdos142QuarterAtlas
