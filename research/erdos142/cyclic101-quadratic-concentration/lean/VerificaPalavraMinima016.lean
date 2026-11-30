import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P16 : canonicalPage 18 7 16 [false,true,true]=bitmap10 16 := by decide +kernel
theorem tab12P16 : canonicalPage 18 7 16 [false,false,true]=bitmap12 16 := by decide +kernel
#print axioms tab12P16
end Erdos142QuarterAtlas
