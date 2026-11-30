import CatalogoDoQuarto
namespace Erdos142QuarterAtlas
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200000
theorem sixSlice16 : orbitInclusive 20 5 16 [true] masks15 := by decide +kernel
theorem sixSlice17 : orbitInclusive 20 5 17 [true] masks15 := by decide +kernel
theorem sixSlice18 : orbitInclusive 20 5 18 [true] masks15 := by decide +kernel
theorem sixSlice19 : orbitInclusive 20 5 19 [true] masks15 := by decide +kernel
#print axioms sixSlice16
end Erdos142QuarterAtlas
