import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P100 : canonicalPage 18 7 100 [false,true,true]=bitmap10 100 := by decide +kernel
theorem tab12P100 : canonicalPage 18 7 100 [false,false,true]=bitmap12 100 := by decide +kernel
#print axioms tab12P100
end Erdos142QuarterAtlas
