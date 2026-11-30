import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P13 : canonicalPage 18 7 13 [false,true,true]=bitmap10 13 := by decide +kernel
theorem tab12P13 : canonicalPage 18 7 13 [false,false,true]=bitmap12 13 := by decide +kernel
#print axioms tab12P13
end Erdos142QuarterAtlas
