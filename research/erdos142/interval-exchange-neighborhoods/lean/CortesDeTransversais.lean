import ReparoPorTransversais
import Mathlib.Data.Finset.Union

/-! Sound deletion rules for the finite transversal search. -/
namespace Erdos142Exchange
open Finset
variable {α : Type*} [DecidableEq α]

def Covers (F : Finset (Finset α)) (D : Finset α) := ∀e∈F,∃x∈e,x∈D

/-- A full budget of disjoint edges leaves exactly one deletion per edge,
so every deletion must belong to the packed union. -/
theorem tight_packing {F P : Finset (Finset α)} {D : Finset α}
    (sub : P⊆F) (sep : ∀e∈P,∀g∈P,e≠g → Disjoint e g) (covered : Covers F D)
    (budget : D.card≤P.card) : D⊆P.biUnion id ∧ D.card=P.card := by
  classical
  let pick (e : ↥P) : α:=Classical.choose (covered e.val (sub e.property))
  have belonging (e : ↥P) : pick e∈e.val ∧ pick e∈D:=
    Classical.choose_spec (covered e.val (sub e.property))
  have inj : Function.Injective pick := by
    intro e g same
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (sep e.val e.property g.val g.property ne) (belonging e).1
      (same ▸ (belonging g).1)
  have contained : P.attach.image pick⊆D := by
    intro x hx
    obtain ⟨e,_,rfl⟩:=mem_image.mp hx
    exact (belonging e).2
  have size : (P.attach.image pick).card=P.card := by rw [card_image_of_injective _ inj,card_attach]
  have equal : P.attach.image pick=D:=eq_of_subset_of_card_le contained (size.symm ▸ budget)
  constructor
  · intro x hx
    obtain ⟨e,_,rfl⟩:=mem_image.mp (equal ▸ hx)
    exact mem_biUnion.mpr ⟨e.val,e.property,(belonging e).1⟩
  · rwa [←equal]

/-- If all active edges containing x also contain y, a cover using x
can switch to y without growing. -/
theorem substitute_site {F : Finset (Finset α)} {D : Finset α} {x y : α} (hx : x∈D)
    (covers : Covers F D) (dominates : ∀e∈F,x∈e → y∈e) :
    Covers F (insert y (D.erase x)) ∧ (insert y (D.erase x)).card≤D.card := by
  constructor
  · intro e he
    obtain ⟨a,ha,hd⟩:=covers e he
    by_cases same : a=x
    · exact ⟨y,dominates e he (same ▸ ha),mem_insert_self _ _⟩
    · exact ⟨a,ha,mem_insert_of_mem (mem_erase.mpr ⟨same,hd⟩)⟩
  · have lower:=card_insert_le y (D.erase x)
    have balance:=card_erase_add_one hx
    omega

#print axioms tight_packing
#print axioms substitute_site
end Erdos142Exchange
