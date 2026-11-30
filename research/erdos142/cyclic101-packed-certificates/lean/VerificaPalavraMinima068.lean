import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P68 : canonicalPage 18 7 68 [false,true,true]=bitmap10 68 := by decide +kernel
theorem tab12P68 : canonicalPage 18 7 68 [false,false,true]=bitmap12 68 := by decide +kernel
#print axioms tab12P68
end Erdos142QuarterAtlas
