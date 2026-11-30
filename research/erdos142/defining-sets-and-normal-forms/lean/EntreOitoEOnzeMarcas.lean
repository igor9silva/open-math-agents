import OitoMarcasEmDuasOrbitas
import OnzePositivosK5
import OnzePositivosK7

/-! Unrestricted defining sets for the two representatives. Seven clues always
leave an alternative, and eleven explicit clues suffice in the full field. -/
namespace Erdos142DefiningSets
open Finset Erdos142Reduction Erdos142Classes
set_option maxRecDepth 100000

private theorem lower {R : Finset G} (ambiguous : ∀ K⊆R,K.card≤7 →
    ∃ A : Finset G,A≠R ∧ K⊆A ∧ A.card=31 ∧ Free A) :
    ∀ n∈definingSizes R,8≤n := by
  rintro n ⟨K,rfl,sub,unique⟩
  by_contra! small
  obtain ⟨A,ne,inside,sz,safe⟩:=ambiguous K sub (by omega)
  exact ne (unique A ⟨safe,sz.ge⟩ inside)

theorem class_five : (∀ n∈definingSizes (representative 5),8≤n) ∧
    11∈definingSizes (representative 5) := by
  refine ⟨lower OitoMarcasNaClasse05.seven_always_ambiguous,?_⟩
  have eq : OnzePositivosK5.solution=representative 5 := by decide +kernel
  refine ⟨OnzePositivosK5.core,OnzePositivosK5.concrete.1,eq ▸ OnzePositivosK5.concrete.2.1,?_⟩
  rintro A ⟨safe,large⟩ clues
  exact (OnzePositivosK5.unique A safe clues large).trans eq

theorem class_seven : (∀ n∈definingSizes (representative 7),8≤n) ∧
    11∈definingSizes (representative 7) := by
  refine ⟨lower OitoMarcasNaClasse07.seven_always_ambiguous,?_⟩
  have eq : OnzePositivosK7.solution=representative 7 := by decide +kernel
  refine ⟨OnzePositivosK7.core,OnzePositivosK7.concrete.1,eq ▸ OnzePositivosK7.concrete.2.1,?_⟩
  rintro A ⟨safe,large⟩ clues
  exact (OnzePositivosK7.unique A safe clues large).trans eq

#print axioms class_five
#print axioms class_seven

theorem bounds_on_two_orbits {R : Finset G} (member : R ∈ twoOrbits) :
    (∀ n ∈ definingSizes R, 8 ≤ n) ∧ 11 ∈ definingSizes R := by
  refine ⟨least_eight_lower_global member, ?_⟩
  apply lift_from_two (P := fun S => 11 ∈ definingSizes S) _ class_five.2 class_seven.2 member
  intro A B transform h
  rwa [global_sizes_affine transform]

#print axioms bounds_on_two_orbits
end Erdos142DefiningSets
