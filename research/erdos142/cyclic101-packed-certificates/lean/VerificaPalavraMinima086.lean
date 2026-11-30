import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P86 : canonicalPage 18 7 86 [false,true,true]=bitmap10 86 := by decide +kernel
theorem tab12P86 : canonicalPage 18 7 86 [false,false,true]=bitmap12 86 := by decide +kernel
#print axioms tab12P86
end Erdos142QuarterAtlas
