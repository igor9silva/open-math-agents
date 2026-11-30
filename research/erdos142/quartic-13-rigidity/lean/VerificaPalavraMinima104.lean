import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P104 : canonicalPage 18 7 104 [false,true,true]=bitmap10 104 := by decide +kernel
theorem tab12P104 : canonicalPage 18 7 104 [false,false,true]=bitmap12 104 := by decide +kernel
#print axioms tab12P104
end Erdos142QuarterAtlas
