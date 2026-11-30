import CatalogoDoQuarto
namespace Erdos142QuarterAtlas
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200000
theorem sixSlice8 : orbitInclusive 20 5 8 [true] masks15 := by decide +kernel
theorem sixSlice9 : orbitInclusive 20 5 9 [true] masks15 := by decide +kernel
theorem sixSlice10 : orbitInclusive 20 5 10 [true] masks15 := by decide +kernel
theorem sixSlice11 : orbitInclusive 20 5 11 [true] masks15 := by decide +kernel
#print axioms sixSlice8
end Erdos142QuarterAtlas
