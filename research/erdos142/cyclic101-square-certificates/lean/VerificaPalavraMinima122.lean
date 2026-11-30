import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P122 : canonicalPage 18 7 122 [false,true,true]=bitmap10 122 := by decide +kernel
theorem tab12P122 : canonicalPage 18 7 122 [false,false,true]=bitmap12 122 := by decide +kernel
#print axioms tab12P122
end Erdos142QuarterAtlas
