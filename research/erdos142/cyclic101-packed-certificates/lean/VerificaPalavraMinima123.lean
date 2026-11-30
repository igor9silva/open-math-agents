import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P123 : canonicalPage 18 7 123 [false,true,true]=bitmap10 123 := by decide +kernel
theorem tab12P123 : canonicalPage 18 7 123 [false,false,true]=bitmap12 123 := by decide +kernel
#print axioms tab12P123
end Erdos142QuarterAtlas
