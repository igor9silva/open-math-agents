import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P44 : canonicalPage 18 7 44 [false,true,true]=bitmap10 44 := by decide +kernel
theorem tab12P44 : canonicalPage 18 7 44 [false,false,true]=bitmap12 44 := by decide +kernel
#print axioms tab12P44
end Erdos142QuarterAtlas
