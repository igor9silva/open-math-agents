import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P27 : canonicalPage 18 7 27 [false,true,true]=bitmap10 27 := by decide +kernel
theorem tab12P27 : canonicalPage 18 7 27 [false,false,true]=bitmap12 27 := by decide +kernel
#print axioms tab12P27
end Erdos142QuarterAtlas
