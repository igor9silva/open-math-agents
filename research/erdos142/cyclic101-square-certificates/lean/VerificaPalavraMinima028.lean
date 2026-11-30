import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P28 : canonicalPage 18 7 28 [false,true,true]=bitmap10 28 := by decide +kernel
theorem tab12P28 : canonicalPage 18 7 28 [false,false,true]=bitmap12 28 := by decide +kernel
#print axioms tab12P28
end Erdos142QuarterAtlas
