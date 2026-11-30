import CatalogoDoQuarto
namespace Erdos142QuarterAtlas
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200000
theorem sixSlice12 : orbitInclusive 20 5 12 [true] masks15 := by decide +kernel
theorem sixSlice13 : orbitInclusive 20 5 13 [true] masks15 := by decide +kernel
theorem sixSlice14 : orbitInclusive 20 5 14 [true] masks15 := by decide +kernel
theorem sixSlice15 : orbitInclusive 20 5 15 [true] masks15 := by decide +kernel
#print axioms sixSlice12
end Erdos142QuarterAtlas
