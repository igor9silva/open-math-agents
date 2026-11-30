import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P89 : canonicalPage 18 7 89 [false,true,true]=bitmap10 89 := by decide +kernel
theorem tab12P89 : canonicalPage 18 7 89 [false,false,true]=bitmap12 89 := by decide +kernel
#print axioms tab12P89
end Erdos142QuarterAtlas
