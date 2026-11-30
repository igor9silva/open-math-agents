import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P20 : canonicalPage 18 7 20 [false,true,true]=bitmap10 20 := by decide +kernel
theorem tab12P20 : canonicalPage 18 7 20 [false,false,true]=bitmap12 20 := by decide +kernel
#print axioms tab12P20
end Erdos142QuarterAtlas
