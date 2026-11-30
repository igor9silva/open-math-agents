import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P38 : canonicalPage 18 7 38 [false,true,true]=bitmap10 38 := by decide +kernel
theorem tab12P38 : canonicalPage 18 7 38 [false,false,true]=bitmap12 38 := by decide +kernel
#print axioms tab12P38
end Erdos142QuarterAtlas
