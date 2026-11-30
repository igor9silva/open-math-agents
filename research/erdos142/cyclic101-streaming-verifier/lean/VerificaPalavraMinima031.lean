import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P31 : canonicalPage 18 7 31 [false,true,true]=bitmap10 31 := by decide +kernel
theorem tab12P31 : canonicalPage 18 7 31 [false,false,true]=bitmap12 31 := by decide +kernel
#print axioms tab12P31
end Erdos142QuarterAtlas
