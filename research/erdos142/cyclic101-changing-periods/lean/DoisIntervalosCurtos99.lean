import RotacoesCiclicas

/-! Two ordinary-kernel interval transfers derived from the unrestricted
cyclic window search at modulus 99. Digits are given by their bit masks. -/
namespace Erdos142NarrowWindows99
open Erdos142CyclicWords

theorem twenty_eight (t : ℕ) :
    28*Set.IsAPOfLengthFree.maxCard 4 t ≤ Set.IsAPOfLengthFree.maxCard 4 ((t-1)*99+58) := by
  have size : (digits 58 248057669542348567).card=28 := by decide +kernel
  rw [←size]
  exact transfer (L:=57) (level:=7) (by decide) (by decide) (by decide +kernel) t

theorem twenty_nine (t : ℕ) :
    29*Set.IsAPOfLengthFree.maxCard 4 t ≤ Set.IsAPOfLengthFree.maxCard 4 ((t-1)*99+62) := by
  have size : (digits 62 2686180583480578413).card=29 := by decide +kernel
  rw [←size]
  exact transfer (L:=61) (level:=7) (by decide) (by decide) (by decide +kernel) t

#print axioms twenty_eight
#print axioms twenty_nine
end Erdos142NarrowWindows99
