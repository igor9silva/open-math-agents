import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P65 : canonicalPage 18 7 65 [false,true,true]=bitmap10 65 := by decide +kernel
theorem tab12P65 : canonicalPage 18 7 65 [false,false,true]=bitmap12 65 := by decide +kernel
#print axioms tab12P65
end Erdos142QuarterAtlas
