import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P32 : canonicalPage 18 7 32 [false,true,true]=bitmap10 32 := by decide +kernel
theorem tab12P32 : canonicalPage 18 7 32 [false,false,true]=bitmap12 32 := by decide +kernel
#print axioms tab12P32
end Erdos142QuarterAtlas
