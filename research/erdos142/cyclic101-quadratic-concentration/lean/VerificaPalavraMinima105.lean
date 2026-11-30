import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P105 : canonicalPage 18 7 105 [false,true,true]=bitmap10 105 := by decide +kernel
theorem tab12P105 : canonicalPage 18 7 105 [false,false,true]=bitmap12 105 := by decide +kernel
#print axioms tab12P105
end Erdos142QuarterAtlas
