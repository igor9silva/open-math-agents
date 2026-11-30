import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P109 : canonicalPage 18 7 109 [false,true,true]=bitmap10 109 := by decide +kernel
theorem tab12P109 : canonicalPage 18 7 109 [false,false,true]=bitmap12 109 := by decide +kernel
#print axioms tab12P109
end Erdos142QuarterAtlas
