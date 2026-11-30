import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P113 : canonicalPage 18 7 113 [false,true,true]=bitmap10 113 := by decide +kernel
theorem tab12P113 : canonicalPage 18 7 113 [false,false,true]=bitmap12 113 := by decide +kernel
#print axioms tab12P113
end Erdos142QuarterAtlas
