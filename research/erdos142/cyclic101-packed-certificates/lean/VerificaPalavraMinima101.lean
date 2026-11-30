import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P101 : canonicalPage 18 7 101 [false,true,true]=bitmap10 101 := by decide +kernel
theorem tab12P101 : canonicalPage 18 7 101 [false,false,true]=bitmap12 101 := by decide +kernel
#print axioms tab12P101
end Erdos142QuarterAtlas
