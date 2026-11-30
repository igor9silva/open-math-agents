import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P88 : canonicalPage 18 7 88 [false,true,true]=bitmap10 88 := by decide +kernel
theorem tab12P88 : canonicalPage 18 7 88 [false,false,true]=bitmap12 88 := by decide +kernel
#print axioms tab12P88
end Erdos142QuarterAtlas
