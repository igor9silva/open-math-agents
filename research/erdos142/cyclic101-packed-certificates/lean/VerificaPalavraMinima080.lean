import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P80 : canonicalPage 18 7 80 [false,true,true]=bitmap10 80 := by decide +kernel
theorem tab12P80 : canonicalPage 18 7 80 [false,false,true]=bitmap12 80 := by decide +kernel
#print axioms tab12P80
end Erdos142QuarterAtlas
