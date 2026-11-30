import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P8 : canonicalPage 18 7 8 [false,true,true]=bitmap10 8 := by decide +kernel
theorem tab12P8 : canonicalPage 18 7 8 [false,false,true]=bitmap12 8 := by decide +kernel
#print axioms tab12P8
end Erdos142QuarterAtlas
