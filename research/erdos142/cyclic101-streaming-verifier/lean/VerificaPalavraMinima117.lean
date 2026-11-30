import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P117 : canonicalPage 18 7 117 [false,true,true]=bitmap10 117 := by decide +kernel
theorem tab12P117 : canonicalPage 18 7 117 [false,false,true]=bitmap12 117 := by decide +kernel
#print axioms tab12P117
end Erdos142QuarterAtlas
