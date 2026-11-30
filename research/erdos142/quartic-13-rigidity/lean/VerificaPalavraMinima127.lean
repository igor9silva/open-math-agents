import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P127 : canonicalPage 18 7 127 [false,true,true]=bitmap10 127 := by decide +kernel
theorem tab12P127 : canonicalPage 18 7 127 [false,false,true]=bitmap12 127 := by decide +kernel
#print axioms tab12P127
end Erdos142QuarterAtlas
