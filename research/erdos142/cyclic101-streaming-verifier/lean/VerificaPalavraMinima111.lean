import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P111 : canonicalPage 18 7 111 [false,true,true]=bitmap10 111 := by decide +kernel
theorem tab12P111 : canonicalPage 18 7 111 [false,false,true]=bitmap12 111 := by decide +kernel
#print axioms tab12P111
end Erdos142QuarterAtlas
