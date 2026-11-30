import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P4 : canonicalPage 18 7 4 [false,true,true]=bitmap10 4 := by decide +kernel
theorem tab12P4 : canonicalPage 18 7 4 [false,false,true]=bitmap12 4 := by decide +kernel
#print axioms tab12P4
end Erdos142QuarterAtlas
