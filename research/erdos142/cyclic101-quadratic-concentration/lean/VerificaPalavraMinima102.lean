import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P102 : canonicalPage 18 7 102 [false,true,true]=bitmap10 102 := by decide +kernel
theorem tab12P102 : canonicalPage 18 7 102 [false,false,true]=bitmap12 102 := by decide +kernel
#print axioms tab12P102
end Erdos142QuarterAtlas
