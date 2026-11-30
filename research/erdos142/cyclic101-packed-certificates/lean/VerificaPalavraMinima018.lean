import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P18 : canonicalPage 18 7 18 [false,true,true]=bitmap10 18 := by decide +kernel
theorem tab12P18 : canonicalPage 18 7 18 [false,false,true]=bitmap12 18 := by decide +kernel
#print axioms tab12P18
end Erdos142QuarterAtlas
