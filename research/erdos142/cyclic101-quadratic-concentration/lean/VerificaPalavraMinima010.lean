import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P10 : canonicalPage 18 7 10 [false,true,true]=bitmap10 10 := by decide +kernel
theorem tab12P10 : canonicalPage 18 7 10 [false,false,true]=bitmap12 10 := by decide +kernel
#print axioms tab12P10
end Erdos142QuarterAtlas
