import TypedQuarticPages

namespace QuarticRoster18
open Finset Erdos142NewPages Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142SquareExamples Erdos142SplitTrees Erdos142ClassOrbits
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def masks : Finset ℕ := {1549943020491519095299783024674, 1559846540805801873616051134498}
def models : Finset (Finset G) := masks.image decoded

theorem known0 : decoded 1549943020491519095299783024674 ∈ family univ :=
  affine_model 1549943020491519095299783024674 14 94 21 (by decide) (by decide +kernel)
theorem listed0 : decoded 1549943020491519095299783024674 ∈ models :=
  mem_image.mpr ⟨1549943020491519095299783024674, by decide +kernel, rfl⟩

theorem known1 : decoded 1559846540805801873616051134498 ∈ family univ :=
  affine_model 1559846540805801873616051134498 15 94 21 (by decide) (by decide +kernel)
theorem listed1 : decoded 1559846540805801873616051134498 ∈ models :=
  mem_image.mpr ⟨1559846540805801873616051134498, by decide +kernel, rfl⟩

theorem known : models ⊆ family univ := by
  intro A h
  obtain ⟨w, hw, rfl⟩ := mem_image.mp h
  simp only [masks, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact known0
  · exact known1

theorem count : models.card = 2 := by decide +kernel

private theorem statistics : ∀ w ∈ masks,
    18 ≤ (half ∩ decoded w).card ∧ 9 ≤ (quarter ∩ decoded w).card ∧
    (∀ i : Fin 25, quarterWord (decoded w) ≤ rotate25 (quarterWord (decoded w)) i.val) ∧
    quarterWord (decoded w) / 2^18 = 18 := by decide +kernel

theorem sound (A : Finset G) (h : A ∈ models) : normalizedAt 18 A := by
  obtain ⟨sz,safe⟩ := member_properties (known h)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  obtain ⟨sq,qu,rot,loc⟩ := statistics w hw
  exact ⟨safe,sz.ge,sq,qu,rot,loc⟩

#print axioms known
#print axioms count
#print axioms sound
end QuarticRoster18
