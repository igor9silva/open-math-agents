import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P2 : canonicalPage 18 7 2 [false,true,true]=bitmap10 2 := by decide +kernel
theorem tab12P2 : canonicalPage 18 7 2 [false,false,true]=bitmap12 2 := by decide +kernel
#print axioms tab12P2
end Erdos142QuarterAtlas
