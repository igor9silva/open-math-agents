import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P83 : canonicalPage 18 7 83 [false,true,true]=bitmap10 83 := by decide +kernel
theorem tab12P83 : canonicalPage 18 7 83 [false,false,true]=bitmap12 83 := by decide +kernel
#print axioms tab12P83
end Erdos142QuarterAtlas
