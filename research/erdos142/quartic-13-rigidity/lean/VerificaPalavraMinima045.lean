import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P45 : canonicalPage 18 7 45 [false,true,true]=bitmap10 45 := by decide +kernel
theorem tab12P45 : canonicalPage 18 7 45 [false,false,true]=bitmap12 45 := by decide +kernel
#print axioms tab12P45
end Erdos142QuarterAtlas
