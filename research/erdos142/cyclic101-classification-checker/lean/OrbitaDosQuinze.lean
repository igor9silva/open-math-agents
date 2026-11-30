import RotacaoFisicaDasSeisFormas
import ExemplosEmPalavras101

/-! The 25 distinct rotations of the 30-point example over the one
extremal 15-point quarter core. -/
namespace Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142SquareExamples Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def denseExample := decoded 0x1a9310c897388000340b11000a
def rotationsOfThirty := (range 25).image (fun h : ℕ => dilate ((16:K)^h) denseExample)

theorem example_free : Free denseExample := decode_free (by decide +kernel)
theorem rotated_sizes : ∀ h : Fin 25,
    (dilate ((16:K)^h.val) denseExample).card=30 ∧
    (quarter∩dilate ((16:K)^h.val) denseExample).card=15 := by decide +kernel
theorem rotation_count : rotationsOfThirty.card=25 := by decide +kernel

theorem rotated_valid {A : Finset K} (h : A∈rotationsOfThirty) :
    Free A ∧ A.card=30 ∧ (quarter∩A).card=15 := by
  obtain ⟨i,hi,rfl⟩:=mem_image.mp h
  exact ⟨free_dilate (pow_ne_zero _ (by decide)) example_free,rotated_sizes ⟨i,mem_range.mp hi⟩⟩

#print axioms rotation_count
#print axioms rotated_valid
end Erdos142QuarterAtlas
