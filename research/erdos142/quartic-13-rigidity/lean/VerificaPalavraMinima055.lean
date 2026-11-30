import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P55 : canonicalPage 18 7 55 [false,true,true]=bitmap10 55 := by decide +kernel
theorem tab12P55 : canonicalPage 18 7 55 [false,false,true]=bitmap12 55 := by decide +kernel
#print axioms tab12P55
end Erdos142QuarterAtlas
