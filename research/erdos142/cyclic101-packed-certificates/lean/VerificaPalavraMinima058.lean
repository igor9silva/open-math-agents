import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P58 : canonicalPage 18 7 58 [false,true,true]=bitmap10 58 := by decide +kernel
theorem tab12P58 : canonicalPage 18 7 58 [false,false,true]=bitmap12 58 := by decide +kernel
#print axioms tab12P58
end Erdos142QuarterAtlas
