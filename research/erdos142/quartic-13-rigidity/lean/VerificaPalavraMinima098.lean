import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P98 : canonicalPage 18 7 98 [false,true,true]=bitmap10 98 := by decide +kernel
theorem tab12P98 : canonicalPage 18 7 98 [false,false,true]=bitmap12 98 := by decide +kernel
#print axioms tab12P98
end Erdos142QuarterAtlas
