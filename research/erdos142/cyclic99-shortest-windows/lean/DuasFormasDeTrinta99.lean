import RotacoesCiclicas

/-! Two affinely inequivalent cyclic 30-point sets in windows of width 67.
One has twelve entries in a single residue class modulo three, while the
other has at most eleven in every such class. -/
namespace Erdos142TwoShortShapes
open Finset Erdos142CyclicWords Erdos142Periodic Erdos142Transfer

def A := digits 67 131041671946533504453
def B := digits 67 89642216391038551351
def fiber (S : Finset ℕ) (c : ℕ) := S.filter (fun x=>x%3=c)
private theorem sizeA : A.card=30 := by decide +kernel
private theorem sizeB : B.card=30 := by decide +kernel
private theorem largeFiber : (fiber A 0).card=12 := by decide +kernel
private theorem smallFibers : ∀j : Fin 3,(fiber B j.val).card≤11 := by decide +kernel

theorem both_free : CyclicFree 4 99 (Lift (A:Set ℕ)) ∧ CyclicFree 4 99 (Lift (B:Set ℕ)) :=
  ⟨cyclic_of_window (level:=7) (by decide) (by decide +kernel),
   cyclic_of_window (level:=7) (by decide) (by decide +kernel)⟩

theorem no_affine_image (u v : ℕ) : A.image (fun x=>(u*x+v)%99)≠B := by
  intro same
  let f:=fun x : ℕ=>(u*x+v)%99
  change A.image f=B at same
  have inj : Set.InjOn f (A:Set ℕ) := card_image_iff.mp (by rw [same,sizeB,sizeA])
  have subA : fiber A 0⊆A := filter_subset _ _
  have sizes : ((fiber A 0).image f).card=12 :=
    (card_image_of_injOn (inj.mono subA)).trans largeFiber
  have into : (fiber A 0).image f ⊆ fiber B (v%3) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
    obtain ⟨member,zero⟩:=mem_filter.mp hx
    apply mem_filter.mpr
    constructor
    · rw [←same]
      exact mem_image_of_mem f member
    · change (u*x+v)%99%3=v%3
      rw [Nat.mod_mod_of_dvd _ (by decide : 3∣99),Nat.add_mod,Nat.mul_mod,zero]
      simp
  have bound:=card_le_card into
  rw [sizes] at bound
  have limit:=smallFibers ⟨v%3,Nat.mod_lt _ (by decide)⟩
  change (fiber B (v%3)).card≤11 at limit
  omega

#print axioms both_free
#print axioms no_affine_image
end Erdos142TwoShortShapes
