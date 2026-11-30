import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P115 : canonicalPage 18 7 115 [false,true,true]=bitmap10 115 := by decide +kernel
theorem tab12P115 : canonicalPage 18 7 115 [false,false,true]=bitmap12 115 := by decide +kernel
#print axioms tab12P115
end Erdos142QuarterAtlas
