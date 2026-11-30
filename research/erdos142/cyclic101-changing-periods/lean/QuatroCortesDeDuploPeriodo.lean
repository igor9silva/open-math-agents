import RotacoesCiclicas
import Representantes101

/-! Four ordinary digit patterns obtained from the twelfth affine representative
of order 101 survive in period 99. They have two affine types in the original
field, and one type in the smaller group. -/
namespace Erdos142SharedDigits
open Finset Erdos142CyclicWords Erdos142Periodic Erdos142Reduction
open Erdos142Transfer (Lift)
open Erdos142Classes (representative)
open Erdos142Moments (image signature signature_image)
set_option maxHeartbeats 3200000
set_option maxRecDepth 40000

def word (i : Fin 4) : ℕ := (#[
  75607946709985688461963,123531527024415986264065,
  309485070139473498615399349,420126520844925369178914817] : Array ℕ)[i.val]!

def length_ (i : Fin 4) : ℕ := if i.val<2 then 77 else 89
def ordinary (i : Fin 4) := digits (length_ i) (word i)
def residues (m : ℕ) (i : Fin 4) : Finset (ZMod m) :=
  (ordinary i).image (fun x : ℕ => (x : ZMod m))

theorem counts : ∀ i : Fin 4,(ordinary i).card=28 := by decide +kernel
private theorem windows : ∀ i : Fin 4,window 99 (word i) 7 0=true ∧
    window 101 (word i) 7 0=true := by decide +kernel

theorem two_periods (i : Fin 4) :
    CyclicFree 4 99 (Lift ((ordinary i) : Set ℕ)) ∧
      CyclicFree 4 101 (Lift ((ordinary i) : Set ℕ)) :=
  ⟨cyclic_of_window (by decide : 99≤2^7) (windows i).1,
   cyclic_of_window (by decide : 101≤2^7) (windows i).2⟩

def removeThree (last : G) : Finset G := representative 11 \ {0,15,last}

theorem source :
    residues 101 0 = image (removeThree 79) 1 100 ∧
    residues 101 1 = image (removeThree 79) 100 77 ∧
    residues 101 2 = image (removeThree 77) 100 66 ∧
    residues 101 3 = image (removeThree 77) 1 22 := by decide +kernel

def smallImage (u v : ZMod 99) :=
  (residues 99 0).image (fun x => u*x+v)

theorem one_type_99 :
    residues 99 0 = smallImage 1 0 ∧ residues 99 1 = smallImage (-1) 76 ∧
    residues 99 2 = smallImage (-1) 65 ∧ residues 99 3 = smallImage 1 23 := by decide +kernel

private theorem tags : ∀ i j : Fin 4, signature (residues 101 i)=signature (residues 101 j) ↔
    (i.val<2 ↔ j.val<2) := by decide +kernel

private theorem motions : ∀ i j : Fin 4,(i.val<2 ↔ j.val<2) →
    image (residues 101 i) 1 0=residues 101 j ∨
    image (residues 101 i) (-1) 76=residues 101 j ∨
    image (residues 101 i) (-1) 88=residues 101 j := by decide +kernel

theorem two_types_101 (i j : Fin 4) :
    (∃ u v : G, u≠0 ∧ image (residues 101 i) u v=residues 101 j) ↔
      (i.val<2 ↔ j.val<2) := by
  constructor
  · rintro ⟨u,v,nu,h⟩
    apply (tags i j).mp
    rw [←h,signature_image _ _ _ nu]
  · intro h
    rcases motions i j h with eq|eq|eq
    · exact ⟨1,0,by decide,eq⟩
    · exact ⟨-1,76,by decide,eq⟩
    · exact ⟨-1,88,by decide,eq⟩

theorem interval_99 (t : ℕ) :
    28*Set.IsAPOfLengthFree.maxCard 4 t ≤ Set.IsAPOfLengthFree.maxCard 4 ((t-1)*99+77) := by
  rw [←counts 0]
  exact transfer (L:=76) (by decide) (by decide) (windows 0).1 t

#print axioms two_periods
#print axioms source
#print axioms two_types_101
#print axioms one_type_99
#print axioms interval_99
end Erdos142SharedDigits
