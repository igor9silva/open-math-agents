import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P40 : canonicalPage 18 7 40 [false,true,true]=bitmap10 40 := by decide +kernel
theorem tab12P40 : canonicalPage 18 7 40 [false,false,true]=bitmap12 40 := by decide +kernel
#print axioms tab12P40
end Erdos142QuarterAtlas
