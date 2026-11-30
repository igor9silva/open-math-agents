import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P42 : canonicalPage 18 7 42 [false,true,true]=bitmap10 42 := by decide +kernel
theorem tab12P42 : canonicalPage 18 7 42 [false,false,true]=bitmap12 42 := by decide +kernel
#print axioms tab12P42
end Erdos142QuarterAtlas
