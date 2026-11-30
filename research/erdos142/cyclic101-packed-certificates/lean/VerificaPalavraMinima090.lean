import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P90 : canonicalPage 18 7 90 [false,true,true]=bitmap10 90 := by decide +kernel
theorem tab12P90 : canonicalPage 18 7 90 [false,false,true]=bitmap12 90 := by decide +kernel
#print axioms tab12P90
end Erdos142QuarterAtlas
