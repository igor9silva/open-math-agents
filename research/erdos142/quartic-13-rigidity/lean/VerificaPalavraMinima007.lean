import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P7 : canonicalPage 18 7 7 [false,true,true]=bitmap10 7 := by decide +kernel
theorem tab12P7 : canonicalPage 18 7 7 [false,false,true]=bitmap12 7 := by decide +kernel
#print axioms tab12P7
end Erdos142QuarterAtlas
