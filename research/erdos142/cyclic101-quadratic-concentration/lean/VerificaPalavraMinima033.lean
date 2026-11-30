import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P33 : canonicalPage 18 7 33 [false,true,true]=bitmap10 33 := by decide +kernel
theorem tab12P33 : canonicalPage 18 7 33 [false,false,true]=bitmap12 33 := by decide +kernel
#print axioms tab12P33
end Erdos142QuarterAtlas
