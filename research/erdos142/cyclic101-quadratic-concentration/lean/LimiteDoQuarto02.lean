import AtlasDoQuarto
namespace Erdos142QuarterAtlas
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200000
theorem quarterSlice8 : page 20 5 8=0 := by decide +kernel
theorem quarterSlice9 : page 20 5 9=0 := by decide +kernel
theorem quarterSlice10 : page 20 5 10=0 := by decide +kernel
theorem quarterSlice11 : page 20 5 11=0 := by decide +kernel
#print axioms quarterSlice8
end Erdos142QuarterAtlas
