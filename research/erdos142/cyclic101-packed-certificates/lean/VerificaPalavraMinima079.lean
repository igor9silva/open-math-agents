import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P79 : canonicalPage 18 7 79 [false,true,true]=bitmap10 79 := by decide +kernel
theorem tab12P79 : canonicalPage 18 7 79 [false,false,true]=bitmap12 79 := by decide +kernel
#print axioms tab12P79
end Erdos142QuarterAtlas
