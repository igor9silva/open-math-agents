import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P53 : canonicalPage 18 7 53 [false,true,true]=bitmap10 53 := by decide +kernel
theorem tab12P53 : canonicalPage 18 7 53 [false,false,true]=bitmap12 53 := by decide +kernel
#print axioms tab12P53
end Erdos142QuarterAtlas
