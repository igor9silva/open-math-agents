import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P54 : canonicalPage 18 7 54 [false,true,true]=bitmap10 54 := by decide +kernel
theorem tab12P54 : canonicalPage 18 7 54 [false,false,true]=bitmap12 54 := by decide +kernel
#print axioms tab12P54
end Erdos142QuarterAtlas
