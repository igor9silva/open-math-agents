import CatalogoDoQuarto
namespace Erdos142QuarterAtlas
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200000
theorem sixSlice4 : orbitInclusive 20 5 4 [true] masks15 := by decide +kernel
theorem sixSlice5 : orbitInclusive 20 5 5 [true] masks15 := by decide +kernel
theorem sixSlice6 : orbitInclusive 20 5 6 [true] masks15 := by decide +kernel
theorem sixSlice7 : orbitInclusive 20 5 7 [true] masks15 := by decide +kernel
#print axioms sixSlice4
end Erdos142QuarterAtlas
