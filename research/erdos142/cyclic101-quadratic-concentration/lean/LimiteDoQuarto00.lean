import AtlasDoQuarto
namespace Erdos142QuarterAtlas
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200000
theorem quarterSlice0 : page 20 5 0=0 := by decide +kernel
theorem quarterSlice1 : page 20 5 1=0 := by decide +kernel
theorem quarterSlice2 : page 20 5 2=0 := by decide +kernel
theorem quarterSlice3 : page 20 5 3=0 := by decide +kernel
#print axioms quarterSlice0
end Erdos142QuarterAtlas
