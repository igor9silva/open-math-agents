import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P48 : canonicalPage 18 7 48 [false,true,true]=bitmap10 48 := by decide +kernel
theorem tab12P48 : canonicalPage 18 7 48 [false,false,true]=bitmap12 48 := by decide +kernel
#print axioms tab12P48
end Erdos142QuarterAtlas
