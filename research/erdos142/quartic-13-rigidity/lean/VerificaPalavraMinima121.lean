import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P121 : canonicalPage 18 7 121 [false,true,true]=bitmap10 121 := by decide +kernel
theorem tab12P121 : canonicalPage 18 7 121 [false,false,true]=bitmap12 121 := by decide +kernel
#print axioms tab12P121
end Erdos142QuarterAtlas
