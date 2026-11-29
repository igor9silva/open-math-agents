import FamiliaRigida

/-! The 16 verified affine classes are inclusion-maximal and closed under legal
single-point exchanges, even without assuming that they exhaust the free 31-sets. -/
namespace Erdos142ClosedFamily
open Erdos142Reduction Erdos142Classes Erdos142Moments Erdos142ClassOrbits
  Erdos142Exchanges Erdos142ExchangeData Erdos142Classification Erdos142Rigidity
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

theorem free_subset {A B : Finset G} (free : Free A) (sub : B⊆A) : Free B := by
  rintro a d hd ⟨h0,h1,h2,h3⟩
  exact free a d hd ⟨sub h0,sub h1,sub h2,sub h3⟩

private theorem missed_deletion : ∀ (i : Fin 16) (y : G), y∉representative i →
    ∃ x∈representative i, ¬listed i x y := by decide +kernel

private theorem saturated_rep {A : Finset G} (free : Free A) (i : Fin 16)
    (sub : representative i ⊆ A) : A=representative i := by
  apply Finset.Subset.antisymm _ sub
  intro y hy
  by_contra absent
  obtain ⟨x,hx,blocked⟩ := missed_deletion i y absent
  apply blocked
  apply (exchange_iff i hx absent).mp
  apply free_subset free
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|h
  · exact hy
  · exact sub (Finset.mem_of_mem_erase h)

theorem saturated {D A : Finset G} (hD : D∈family Finset.univ)
    (free : Free A) (sub : D⊆A) : A=D := by
  obtain ⟨i,_,u,v,hu,rfl⟩ := mem_family.mp hD
  let B := image A u⁻¹ (-(u⁻¹*v))
  have restore : image (image (representative i) u v) u⁻¹ (-(u⁻¹*v))=representative i := by
    rw [image_image,inv_mul_cancel₀ hu,add_neg_cancel]
    simp [image]
  have included : representative i⊆B := by
    rw [←restore]
    exact Finset.image_subset_image sub
  obtain ⟨sz,good⟩ := preserves free (u⁻¹,-(u⁻¹*v)) (inv_ne_zero hu)
  have same := saturated_rep good i included
  have old := (preserves (Erdos142Classes.free i) (u,v) hu).1
  have count := congrArg Finset.card same
  change B.card=A.card at sz
  change (image (representative i) u v).card=(representative i).card at old
  change B.card=(representative i).card at count
  exact (Finset.eq_of_subset_of_card_le sub (sz.symm.trans (count.trans old.symm)).le).symm

theorem exchange_closed {A : Finset G} (hA : A∈family Finset.univ)
    {x y : G} (hx : x∈A) (hy : y∉A) (good : Free (exchange A x y)) :
    exchange A x y∈family Finset.univ := by
  obtain ⟨i,_,u,v,hu,rfl⟩ := mem_family.mp hA
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  let b := u⁻¹*(y-v)
  have eb : u*b+v=y := by
    dsimp [b]
    rw [←mul_assoc,mul_inv_cancel₀ hu,one_mul,sub_add_cancel]
  have hb : b∉representative i := fun h => hy (Finset.mem_image.mpr ⟨b,h,eb⟩)
  rw [←eb,affine_exchange _ _ _ _ _ hu] at good ⊢
  have moves := (exchange_iff i ha hb).mp (reflects hu good)
  obtain ⟨m,hm,pair⟩ := List.mem_map.mp moves
  obtain ⟨hs,target⟩ := move_image i m hm
  have ends : m.x=a ∧ m.y=b := Prod.mk.inj pair
  rw [←ends.1,←ends.2,target,image_image]
  exact mem_family.mpr ⟨m.dest,Finset.mem_univ _,_,_,mul_ne_zero hu hs,rfl⟩

/-- Full classification of the 31-sets alone implies the global upper bound. -/
theorem upper_of_classification
    (classified : ∀ B : Finset G, B.card=31 → Free B → B∈family Finset.univ)
    {A : Finset G} (free : Free A) : A.card≤31 := by
  by_contra! large
  obtain ⟨B,sub,size⟩ := Finset.exists_subset_card_eq (show 31≤A.card by omega)
  have eq := saturated (classified B size (free_subset free sub)) free sub
  rw [eq,size] at large
  omega

#print axioms saturated
#print axioms exchange_closed
#print axioms upper_of_classification
end Erdos142ClosedFamily
