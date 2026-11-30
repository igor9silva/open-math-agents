import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P82 : canonicalPage 18 7 82 [false,true,true]=bitmap10 82 := by decide +kernel
theorem tab12P82 : canonicalPage 18 7 82 [false,false,true]=bitmap12 82 := by decide +kernel
#print axioms tab12P82
end Erdos142QuarterAtlas
