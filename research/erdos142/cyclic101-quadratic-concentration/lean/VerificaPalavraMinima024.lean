import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P24 : canonicalPage 18 7 24 [false,true,true]=bitmap10 24 := by decide +kernel
theorem tab12P24 : canonicalPage 18 7 24 [false,false,true]=bitmap12 24 := by decide +kernel
#print axioms tab12P24
end Erdos142QuarterAtlas
