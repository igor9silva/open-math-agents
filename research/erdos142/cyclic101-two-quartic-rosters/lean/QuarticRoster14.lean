import TypedQuarticPages

namespace QuarticRoster14
open Finset Erdos142NewPages Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas
open Erdos142SquareExamples Erdos142SplitTrees Erdos142ClassOrbits
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def masks : Finset ℕ := {40260562954455356883752474755, 356743150918517610242506109394, 637291937884511732353971865659, 646575697145872856340480739362, 647155981539287878344339703842, 653965452232207874605327665723, 653965452233360796109934512691, 654004128414855357766746327611, 656441332310778635154857478715, 656441332310778635155125913659, 656441332311931556659464325683, 656441332311931556659732760627}
def models : Finset (Finset G) := masks.image decoded

theorem known0 : decoded 40260562954455356883752474755 ∈ family univ :=
  affine_model 40260562954455356883752474755 12 94 79 (by decide) (by decide +kernel)
theorem listed0 : decoded 40260562954455356883752474755 ∈ models :=
  mem_image.mpr ⟨40260562954455356883752474755, by decide +kernel, rfl⟩

theorem known1 : decoded 356743150918517610242506109394 ∈ family univ :=
  affine_model 356743150918517610242506109394 10 45 12 (by decide) (by decide +kernel)
theorem listed1 : decoded 356743150918517610242506109394 ∈ models :=
  mem_image.mpr ⟨356743150918517610242506109394, by decide +kernel, rfl⟩

theorem known2 : decoded 637291937884511732353971865659 ∈ family univ :=
  affine_model 637291937884511732353971865659 10 64 53 (by decide) (by decide +kernel)
theorem listed2 : decoded 637291937884511732353971865659 ∈ models :=
  mem_image.mpr ⟨637291937884511732353971865659, by decide +kernel, rfl⟩

theorem known3 : decoded 646575697145872856340480739362 ∈ family univ :=
  affine_model 646575697145872856340480739362 3 79 78 (by decide) (by decide +kernel)
theorem listed3 : decoded 646575697145872856340480739362 ∈ models :=
  mem_image.mpr ⟨646575697145872856340480739362, by decide +kernel, rfl⟩

theorem known4 : decoded 647155981539287878344339703842 ∈ family univ :=
  affine_model 647155981539287878344339703842 4 79 78 (by decide) (by decide +kernel)
theorem listed4 : decoded 647155981539287878344339703842 ∈ models :=
  mem_image.mpr ⟨647155981539287878344339703842, by decide +kernel, rfl⟩

theorem known5 : decoded 653965452232207874605327665723 ∈ family univ :=
  affine_model 653965452232207874605327665723 7 16 72 (by decide) (by decide +kernel)
theorem listed5 : decoded 653965452232207874605327665723 ∈ models :=
  mem_image.mpr ⟨653965452232207874605327665723, by decide +kernel, rfl⟩

theorem known6 : decoded 653965452233360796109934512691 ∈ family univ :=
  affine_model 653965452233360796109934512691 5 47 1 (by decide) (by decide +kernel)
theorem listed6 : decoded 653965452233360796109934512691 ∈ models :=
  mem_image.mpr ⟨653965452233360796109934512691, by decide +kernel, rfl⟩

theorem known7 : decoded 654004128414855357766746327611 ∈ family univ :=
  affine_model 654004128414855357766746327611 10 16 72 (by decide) (by decide +kernel)
theorem listed7 : decoded 654004128414855357766746327611 ∈ models :=
  mem_image.mpr ⟨654004128414855357766746327611, by decide +kernel, rfl⟩

theorem known8 : decoded 656441332310778635154857478715 ∈ family univ :=
  affine_model 656441332310778635154857478715 2 99 16 (by decide) (by decide +kernel)
theorem listed8 : decoded 656441332310778635154857478715 ∈ models :=
  mem_image.mpr ⟨656441332310778635154857478715, by decide +kernel, rfl⟩

theorem known9 : decoded 656441332310778635155125913659 ∈ family univ :=
  affine_model 656441332310778635155125913659 8 16 72 (by decide) (by decide +kernel)
theorem listed9 : decoded 656441332310778635155125913659 ∈ models :=
  mem_image.mpr ⟨656441332310778635155125913659, by decide +kernel, rfl⟩

theorem known10 : decoded 656441332311931556659464325683 ∈ family univ :=
  affine_model 656441332311931556659464325683 3 47 1 (by decide) (by decide +kernel)
theorem listed10 : decoded 656441332311931556659464325683 ∈ models :=
  mem_image.mpr ⟨656441332311931556659464325683, by decide +kernel, rfl⟩

theorem known11 : decoded 656441332311931556659732760627 ∈ family univ :=
  affine_model 656441332311931556659732760627 4 47 1 (by decide) (by decide +kernel)
theorem listed11 : decoded 656441332311931556659732760627 ∈ models :=
  mem_image.mpr ⟨656441332311931556659732760627, by decide +kernel, rfl⟩

theorem known : models ⊆ family univ := by
  intro A h
  obtain ⟨w, hw, rfl⟩ := mem_image.mp h
  simp only [masks, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact known0
  · exact known1
  · exact known2
  · exact known3
  · exact known4
  · exact known5
  · exact known6
  · exact known7
  · exact known8
  · exact known9
  · exact known10
  · exact known11

theorem count : models.card = 12 := by decide +kernel

private theorem statistics : ∀ w ∈ masks,
    18 ≤ (half ∩ decoded w).card ∧ 9 ≤ (quarter ∩ decoded w).card ∧
    (∀ i : Fin 25, quarterWord (decoded w) ≤ rotate25 (quarterWord (decoded w)) i.val) ∧
    quarterWord (decoded w) / 2^18 = 14 := by decide +kernel

theorem sound (A : Finset G) (h : A ∈ models) : normalizedAt 14 A := by
  obtain ⟨sz,safe⟩ := member_properties (known h)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  obtain ⟨sq,qu,rot,loc⟩ := statistics w hw
  exact ⟨safe,sz.ge,sq,qu,rot,loc⟩

#print axioms known
#print axioms count
#print axioms sound
end QuarticRoster14
