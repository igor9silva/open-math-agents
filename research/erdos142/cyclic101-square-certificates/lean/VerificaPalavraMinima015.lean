import TabelasDePalavrasCanonicas
namespace Erdos142QuarterAtlas
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2200000
theorem tab10P15 : canonicalPage 18 7 15 [false,true,true]=bitmap10 15 := by decide +kernel
theorem tab12P15 : canonicalPage 18 7 15 [false,false,true]=bitmap12 15 := by decide +kernel
#print axioms tab12P15
end Erdos142QuarterAtlas
