import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P60 : canonicalPage 18 7 60 [false,true,true]=bitmap10 60 := by decide +kernel
theorem tab12P60 : canonicalPage 18 7 60 [false,false,true]=bitmap12 60 := by decide +kernel
#print axioms tab12P60
end Erdos142QuarterAtlas
