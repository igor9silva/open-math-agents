import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P61 : canonicalPage 18 7 61 [false,true,true]=bitmap10 61 := by decide +kernel
theorem tab12P61 : canonicalPage 18 7 61 [false,false,true]=bitmap12 61 := by decide +kernel
#print axioms tab12P61
end Erdos142QuarterAtlas
