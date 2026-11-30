import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P91 : canonicalPage 18 7 91 [false,true,true]=bitmap10 91 := by decide +kernel
theorem tab12P91 : canonicalPage 18 7 91 [false,false,true]=bitmap12 91 := by decide +kernel
#print axioms tab12P91
end Erdos142QuarterAtlas
