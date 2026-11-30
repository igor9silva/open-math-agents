import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P35 : canonicalPage 18 7 35 [false,true,true]=bitmap10 35 := by decide +kernel
theorem tab12P35 : canonicalPage 18 7 35 [false,false,true]=bitmap12 35 := by decide +kernel
#print axioms tab12P35
end Erdos142QuarterAtlas
