import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P6 : canonicalPage 18 7 6 [false,true,true]=bitmap10 6 := by decide +kernel
theorem tab12P6 : canonicalPage 18 7 6 [false,false,true]=bitmap12 6 := by decide +kernel
#print axioms tab12P6
end Erdos142QuarterAtlas
