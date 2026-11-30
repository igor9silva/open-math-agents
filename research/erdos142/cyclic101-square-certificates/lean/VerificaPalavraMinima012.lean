import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P12 : canonicalPage 18 7 12 [false,true,true]=bitmap10 12 := by decide +kernel
theorem tab12P12 : canonicalPage 18 7 12 [false,false,true]=bitmap12 12 := by decide +kernel
#print axioms tab12P12
end Erdos142QuarterAtlas
