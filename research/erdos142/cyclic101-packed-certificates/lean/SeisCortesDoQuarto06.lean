import CatalogoDoQuarto
namespace Erdos142QuarterAtlas
set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2200000
theorem sixSlice24 : orbitInclusive 20 5 24 [true] masks15 := by decide +kernel
theorem sixSlice25 : orbitInclusive 20 5 25 [true] masks15 := by decide +kernel
theorem sixSlice26 : orbitInclusive 20 5 26 [true] masks15 := by decide +kernel
theorem sixSlice27 : orbitInclusive 20 5 27 [true] masks15 := by decide +kernel
#print axioms sixSlice24
end Erdos142QuarterAtlas
