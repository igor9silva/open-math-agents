import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P59 : canonicalPage 18 7 59 [false,true,true]=bitmap10 59 := by decide +kernel
theorem tab12P59 : canonicalPage 18 7 59 [false,false,true]=bitmap12 59 := by decide +kernel
#print axioms tab12P59
end Erdos142QuarterAtlas
