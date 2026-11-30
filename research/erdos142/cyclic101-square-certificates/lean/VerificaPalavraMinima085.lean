import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P85 : canonicalPage 18 7 85 [false,true,true]=bitmap10 85 := by decide +kernel
theorem tab12P85 : canonicalPage 18 7 85 [false,false,true]=bitmap12 85 := by decide +kernel
#print axioms tab12P85
end Erdos142QuarterAtlas
