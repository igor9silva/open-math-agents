import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P69 : canonicalPage 18 7 69 [false,true,true]=bitmap10 69 := by decide +kernel
theorem tab12P69 : canonicalPage 18 7 69 [false,false,true]=bitmap12 69 := by decide +kernel
#print axioms tab12P69
end Erdos142QuarterAtlas
