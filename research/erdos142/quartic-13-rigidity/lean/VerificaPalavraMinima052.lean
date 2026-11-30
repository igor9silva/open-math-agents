import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P52 : canonicalPage 18 7 52 [false,true,true]=bitmap10 52 := by decide +kernel
theorem tab12P52 : canonicalPage 18 7 52 [false,false,true]=bitmap12 52 := by decide +kernel
#print axioms tab12P52
end Erdos142QuarterAtlas
