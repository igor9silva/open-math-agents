import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P46 : canonicalPage 18 7 46 [false,true,true]=bitmap10 46 := by decide +kernel
theorem tab12P46 : canonicalPage 18 7 46 [false,false,true]=bitmap12 46 := by decide +kernel
#print axioms tab12P46
end Erdos142QuarterAtlas
