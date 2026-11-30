import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P25 : canonicalPage 18 7 25 [false,true,true]=bitmap10 25 := by decide +kernel
theorem tab12P25 : canonicalPage 18 7 25 [false,false,true]=bitmap12 25 := by decide +kernel
#print axioms tab12P25
end Erdos142QuarterAtlas
