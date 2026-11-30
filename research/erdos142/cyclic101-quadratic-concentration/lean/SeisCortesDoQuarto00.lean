import CatalogoDoQuarto
namespace Erdos142QuarterAtlas
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200000
theorem sixSlice0 : orbitInclusive 20 5 0 [true] masks15 := by decide +kernel
theorem sixSlice1 : orbitInclusive 20 5 1 [true] masks15 := by decide +kernel
theorem sixSlice2 : orbitInclusive 20 5 2 [true] masks15 := by decide +kernel
theorem sixSlice3 : orbitInclusive 20 5 3 [true] masks15 := by decide +kernel
#print axioms sixSlice0
end Erdos142QuarterAtlas
