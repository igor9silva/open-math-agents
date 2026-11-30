import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P66 : canonicalPage 18 7 66 [false,true,true]=bitmap10 66 := by decide +kernel
theorem tab12P66 : canonicalPage 18 7 66 [false,false,true]=bitmap12 66 := by decide +kernel
#print axioms tab12P66
end Erdos142QuarterAtlas
