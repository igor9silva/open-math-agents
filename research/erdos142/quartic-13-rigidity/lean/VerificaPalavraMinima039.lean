import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P39 : canonicalPage 18 7 39 [false,true,true]=bitmap10 39 := by decide +kernel
theorem tab12P39 : canonicalPage 18 7 39 [false,false,true]=bitmap12 39 := by decide +kernel
#print axioms tab12P39
end Erdos142QuarterAtlas
