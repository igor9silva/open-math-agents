import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P49 : canonicalPage 18 7 49 [false,true,true]=bitmap10 49 := by decide +kernel
theorem tab12P49 : canonicalPage 18 7 49 [false,false,true]=bitmap12 49 := by decide +kernel
#print axioms tab12P49
end Erdos142QuarterAtlas
