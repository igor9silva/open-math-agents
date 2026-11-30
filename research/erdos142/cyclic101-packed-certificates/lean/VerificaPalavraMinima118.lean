import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P118 : canonicalPage 18 7 118 [false,true,true]=bitmap10 118 := by decide +kernel
theorem tab12P118 : canonicalPage 18 7 118 [false,false,true]=bitmap12 118 := by decide +kernel
#print axioms tab12P118
end Erdos142QuarterAtlas
