import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P106 : canonicalPage 18 7 106 [false,true,true]=bitmap10 106 := by decide +kernel
theorem tab12P106 : canonicalPage 18 7 106 [false,false,true]=bitmap12 106 := by decide +kernel
#print axioms tab12P106
end Erdos142QuarterAtlas
