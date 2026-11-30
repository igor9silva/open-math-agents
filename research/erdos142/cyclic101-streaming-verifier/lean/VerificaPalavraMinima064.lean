import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P64 : canonicalPage 18 7 64 [false,true,true]=bitmap10 64 := by decide +kernel
theorem tab12P64 : canonicalPage 18 7 64 [false,false,true]=bitmap12 64 := by decide +kernel
#print axioms tab12P64
end Erdos142QuarterAtlas
