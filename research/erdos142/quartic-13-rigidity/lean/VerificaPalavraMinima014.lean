import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P14 : canonicalPage 18 7 14 [false,true,true]=bitmap10 14 := by decide +kernel
theorem tab12P14 : canonicalPage 18 7 14 [false,false,true]=bitmap12 14 := by decide +kernel
#print axioms tab12P14
end Erdos142QuarterAtlas
