import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P114 : canonicalPage 18 7 114 [false,true,true]=bitmap10 114 := by decide +kernel
theorem tab12P114 : canonicalPage 18 7 114 [false,false,true]=bitmap12 114 := by decide +kernel
#print axioms tab12P114
end Erdos142QuarterAtlas
