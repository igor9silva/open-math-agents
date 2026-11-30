import AtlasDoQuarto
namespace Erdos142QuarterAtlas
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200000
theorem quarterSlice4 : page 20 5 4=0 := by decide +kernel
theorem quarterSlice5 : page 20 5 5=0 := by decide +kernel
theorem quarterSlice6 : page 20 5 6=0 := by decide +kernel
theorem quarterSlice7 : page 20 5 7=0 := by decide +kernel
#print axioms quarterSlice4
end Erdos142QuarterAtlas
