import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P50 : canonicalPage 18 7 50 [false,true,true]=bitmap10 50 := by decide +kernel
theorem tab12P50 : canonicalPage 18 7 50 [false,false,true]=bitmap12 50 := by decide +kernel
#print axioms tab12P50
end Erdos142QuarterAtlas
