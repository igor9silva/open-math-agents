import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P37 : canonicalPage 18 7 37 [false,true,true]=bitmap10 37 := by decide +kernel
theorem tab12P37 : canonicalPage 18 7 37 [false,false,true]=bitmap12 37 := by decide +kernel
#print axioms tab12P37
end Erdos142QuarterAtlas
