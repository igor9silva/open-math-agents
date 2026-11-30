import CatalogoDoQuarto
namespace Erdos142QuarterAtlas
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200000
theorem sixSlice20 : orbitInclusive 20 5 20 [true] masks15 := by decide +kernel
theorem sixSlice21 : orbitInclusive 20 5 21 [true] masks15 := by decide +kernel
theorem sixSlice22 : orbitInclusive 20 5 22 [true] masks15 := by decide +kernel
theorem sixSlice23 : orbitInclusive 20 5 23 [true] masks15 := by decide +kernel
#print axioms sixSlice20
end Erdos142QuarterAtlas
