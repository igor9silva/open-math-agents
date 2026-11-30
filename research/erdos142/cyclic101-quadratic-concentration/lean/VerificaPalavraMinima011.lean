import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P11 : canonicalPage 18 7 11 [false,true,true]=bitmap10 11 := by decide +kernel
theorem tab12P11 : canonicalPage 18 7 11 [false,false,true]=bitmap12 11 := by decide +kernel
#print axioms tab12P11
end Erdos142QuarterAtlas
