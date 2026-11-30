import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P112 : canonicalPage 18 7 112 [false,true,true]=bitmap10 112 := by decide +kernel
theorem tab12P112 : canonicalPage 18 7 112 [false,false,true]=bitmap12 112 := by decide +kernel
#print axioms tab12P112
end Erdos142QuarterAtlas
