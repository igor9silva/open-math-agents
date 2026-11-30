import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P67 : canonicalPage 18 7 67 [false,true,true]=bitmap10 67 := by decide +kernel
theorem tab12P67 : canonicalPage 18 7 67 [false,false,true]=bitmap12 67 := by decide +kernel
#print axioms tab12P67
end Erdos142QuarterAtlas
