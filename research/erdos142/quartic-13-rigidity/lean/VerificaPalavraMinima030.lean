import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P30 : canonicalPage 18 7 30 [false,true,true]=bitmap10 30 := by decide +kernel
theorem tab12P30 : canonicalPage 18 7 30 [false,false,true]=bitmap12 30 := by decide +kernel
#print axioms tab12P30
end Erdos142QuarterAtlas
