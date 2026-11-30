import Orbitas101
import Normaliza31

/-! The sixteen explicitly checked cyclic families fit in windows of lengths 76 to 81.
Every shorter window is excluded separately on each orbit. -/
namespace Erdos142Widths
open Erdos142Reduction Erdos142Moments Erdos142Classes Erdos142Classification
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def width (i : Fin 16) : ℕ :=
  [76,76,76,79,79,79,79,80,80,80,80,80,80,81,81,81].getD i.val 0

private def lower (i : Fin 16) : Prop := ∀ u : G, u≠0 → ∀ v : G,
  ∃ x ∈ representative i, width i ≤ (u*x+v).val+1

private instance (i : Fin 16) : Decidable (lower i) := by
  unfold lower
  infer_instance

private theorem lower0 : lower 0 := by decide +kernel
private theorem lower1 : lower 1 := by decide +kernel
private theorem lower2 : lower 2 := by decide +kernel
private theorem lower3 : lower 3 := by decide +kernel
private theorem lower4 : lower 4 := by decide +kernel
private theorem lower5 : lower 5 := by decide +kernel
private theorem lower6 : lower 6 := by decide +kernel
private theorem lower7 : lower 7 := by decide +kernel
private theorem lower8 : lower 8 := by decide +kernel
private theorem lower9 : lower 9 := by decide +kernel
private theorem lower10 : lower 10 := by decide +kernel
private theorem lower11 : lower 11 := by decide +kernel
private theorem lower12 : lower 12 := by decide +kernel
private theorem lower13 : lower 13 := by decide +kernel
private theorem lower14 : lower 14 := by decide +kernel
private theorem lower15 : lower 15 := by decide +kernel

private theorem bounds (i : Fin 16) : lower i := by
  fin_cases i
  · exact lower0
  · exact lower1
  · exact lower2
  · exact lower3
  · exact lower4
  · exact lower5
  · exact lower6
  · exact lower7
  · exact lower8
  · exact lower9
  · exact lower10
  · exact lower11
  · exact lower12
  · exact lower13
  · exact lower14
  · exact lower15

/-- Exact minimum interval length over all affine images, with the identity attaining it. -/
theorem sharp_width (i : Fin 16) :
    (∀ x∈representative i, x.val < width i) ∧
    ∀ u v : G, u≠0 → ∀ w : ℕ, (∀ x∈image (representative i) u v, x.val<w) → width i≤w := by
  constructor
  · revert i
    decide +kernel
  · intro u v hu w room
    obtain ⟨x,hx,top⟩ := bounds i u hu v
    have fits := room (u*x+v) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    omega

#print axioms sharp_width
end Erdos142Widths
