import CopiasNucleo101
import Nucleo28Result

/-! The pilot's 5,050 affine twelve-point cores each have exact extension
capacity 28. The upper certificate and the 28-point example are replayed. -/
namespace Erdos142AffineCapacity
open Finset Erdos142Reduction Erdos142RootCopies
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 16000
set_option maxHeartbeats 1900000

def feasible (C : Finset G) : Set ℕ := {j | ∃ A : Finset G, C ⊆ A ∧ Free A ∧ A.card=j}

theorem exact_image {C : Finset G} {m : ℕ} (exactC : IsGreatest (feasible C) m)
    (u v : G) (nz : u ≠ 0) : IsGreatest (feasible (transform C (u,v))) m := by
  obtain ⟨A,sub,good,card⟩ := exactC.1
  have inverse (y : G) : y ∈ transform A (u,v) ↔ (y-v)/u ∈ A := by
    constructor
    · intro member
      obtain ⟨x,hx,eq⟩ := mem_image.mp member
      change u*x+v=y at eq
      have back : (y-v)/u=x := (div_eq_iff nz).mpr (by rw [←eq]; ring)
      simpa only [back] using hx
    · intro member
      refine mem_image.mpr ⟨(y-v)/u,member,?_⟩
      change u*((y-v)/u)+v=y
      rw [mul_comm u,div_mul_cancel₀ _ nz,sub_add_cancel]
  have moved : Free (transform A (u,v)) := by
    rintro a d hd ⟨h0,h1,h2,h3⟩
    apply good ((a-v)/u) (d/u) (div_ne_zero hd nz)
    refine ⟨(inverse _).mp h0,?_,?_,?_⟩
    · convert (inverse _).mp h1 using 1; ring
    · convert (inverse _).mp h2 using 1; ring
    · convert (inverse _).mp h3 using 1; ring
  have inj : Function.Injective (fun x : G => u*x+v) :=
    fun _ _ h => mul_left_cancel₀ nz (add_right_cancel h)
  constructor
  · exact ⟨transform A (u,v),image_subset_image sub,moved,(card_image_of_injective _ inj).trans card⟩
  · rintro _ ⟨B,inside,free,rfl⟩
    exact transfer (fun T hT contains => exactC.2 ⟨T,contains,hT,rfl⟩) free u v nz inside

theorem all_5050 : copies.card=5050 ∧ ∀ C ∈ copies, IsGreatest (feasible C) 28 := by
  refine ⟨Erdos142RootCopies.count,?_⟩
  intro C hC
  obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp hC
  have pos := (mem_filter.mp (mem_product.mp hp).1).2.1
  have nz : u ≠ 0 := by
    intro zero
    subst u
    simpa using pos
  exact exact_image (C:=Nucleo28Result.core) Nucleo28Result.exact_capacity u v nz

#print axioms all_5050
end Erdos142AffineCapacity
