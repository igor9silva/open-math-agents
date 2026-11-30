import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P41 : canonicalPage 18 7 41 [false,true,true]=bitmap10 41 := by decide +kernel
theorem tab12P41 : canonicalPage 18 7 41 [false,false,true]=bitmap12 41 := by decide +kernel
#print axioms tab12P41
end Erdos142QuarterAtlas
