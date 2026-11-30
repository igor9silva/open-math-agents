import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P73 : canonicalPage 18 7 73 [false,true,true]=bitmap10 73 := by decide +kernel
theorem tab12P73 : canonicalPage 18 7 73 [false,false,true]=bitmap12 73 := by decide +kernel
#print axioms tab12P73
end Erdos142QuarterAtlas
