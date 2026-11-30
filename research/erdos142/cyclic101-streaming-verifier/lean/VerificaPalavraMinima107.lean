import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P107 : canonicalPage 18 7 107 [false,true,true]=bitmap10 107 := by decide +kernel
theorem tab12P107 : canonicalPage 18 7 107 [false,false,true]=bitmap12 107 := by decide +kernel
#print axioms tab12P107
end Erdos142QuarterAtlas
