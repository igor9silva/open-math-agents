import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P17 : canonicalPage 18 7 17 [false,true,true]=bitmap10 17 := by decide +kernel
theorem tab12P17 : canonicalPage 18 7 17 [false,false,true]=bitmap12 17 := by decide +kernel
#print axioms tab12P17
end Erdos142QuarterAtlas
