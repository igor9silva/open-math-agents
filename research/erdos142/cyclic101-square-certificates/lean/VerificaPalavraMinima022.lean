import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P22 : canonicalPage 18 7 22 [false,true,true]=bitmap10 22 := by decide +kernel
theorem tab12P22 : canonicalPage 18 7 22 [false,false,true]=bitmap12 22 := by decide +kernel
#print axioms tab12P22
end Erdos142QuarterAtlas
