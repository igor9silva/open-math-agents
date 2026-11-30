import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P78 : canonicalPage 18 7 78 [false,true,true]=bitmap10 78 := by decide +kernel
theorem tab12P78 : canonicalPage 18 7 78 [false,false,true]=bitmap12 78 := by decide +kernel
#print axioms tab12P78
end Erdos142QuarterAtlas
