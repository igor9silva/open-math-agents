import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P62 : canonicalPage 18 7 62 [false,true,true]=bitmap10 62 := by decide +kernel
theorem tab12P62 : canonicalPage 18 7 62 [false,false,true]=bitmap12 62 := by decide +kernel
#print axioms tab12P62
end Erdos142QuarterAtlas
