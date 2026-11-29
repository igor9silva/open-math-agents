import FamiliaFechada101

/-! All free extensions of each 30-element shadow stay in the known affine family. -/
namespace Erdos142ThirtyShadow
open Finset Erdos142Reduction Erdos142Moments Erdos142Classes Erdos142ClassOrbits
  Erdos142Exchanges Erdos142ExchangeData Erdos142Rigidity Erdos142ClosedFamily
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

theorem known_size {D : Finset G} (known : D∈family univ) : D.card=31 := by
  obtain ⟨i,_,u,v,nz,rfl⟩ := mem_family.mp known
  exact (preserves (Erdos142Classes.free i) (u,v) nz).1.trans (Erdos142Classes.size i)

theorem from_shadow {A B D : Finset G} (known : D∈family univ) (size : B.card=30)
    (deleted : B⊆D) (inside : B⊆A) (free : Free A) (large : 31≤A.card) : A∈family univ := by
  obtain ⟨x,hx,old⟩ := exists_eq_insert_iff.mpr ⟨deleted,by rw [size,known_size known]⟩
  obtain ⟨y,hy,new⟩ := exists_mem_notMem_of_card_lt_card (show B.card<A.card by omega)
  have inA : insert y B⊆A := insert_subset hy inside
  by_cases eq : y=x
  · subst y
    rw [old] at inA
    rwa [saturated known free inA]
  · have erased : D.erase x=B := by rw [←old,erase_insert hx]
    have xin : x∈D := old ▸ mem_insert_self _ _
    have outside : y∉D := by simpa [←old,new] using eq
    have kept : Free (exchange D x y) := by
      rw [exchange,erased]
      exact free_subset free inA
    have member := exchange_closed known xin outside kept
    rw [exchange,erased] at member
    rwa [saturated member free inA]

/-- A hypothetical 32-set can share at most 29 points with every known 31-set. -/
theorem intersection_bound {A D : Finset G} (known : D∈family univ) (free : Free A)
    (large : 31≤A.card) (unknown : A∉family univ) : (A∩D).card≤29 := by
  by_contra! many
  obtain ⟨B,sub,size⟩ := exists_subset_card_eq (show 30≤(A∩D).card by omega)
  exact unknown (from_shadow known size (sub.trans inter_subset_right) (sub.trans inter_subset_left) free large)

private theorem row_function : ∀ (i : Fin 16), ∀ m∈row i, ∀ n∈row i,
    m.x=n.x → m.y=n.y := by decide +kernel

private theorem unique_row (i : Fin 16) (x y : G) (hy : listed i x y) (z : G)
    (hz : listed i x z) : y=z := by
  obtain ⟨m,hm,em⟩ := List.mem_map.mp hy
  obtain ⟨n,hn,en⟩ := List.mem_map.mp hz
  obtain ⟨mx,my⟩ := Prod.mk.inj em
  obtain ⟨nx,ny⟩ := Prod.mk.inj en
  exact my.symm.trans ((row_function i m hm n hn (mx.trans nx.symm)).trans ny)

theorem unique_swap {D : Finset G} (known : D∈family univ) {x y z : G}
    (hx : x∈D) (hy : y∉D) (hz : z∉D) (yes : Free (exchange D x y))
    (also : Free (exchange D x z)) : y=z := by
  obtain ⟨i,_,u,v,hu,rfl⟩ := mem_family.mp known
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  let back := fun t : G => u⁻¹*(t-v)
  have recovers (t : G) : u*back t+v=t := by
    dsimp [back]
    rw [←mul_assoc,mul_inv_cancel₀ hu,one_mul,sub_add_cancel]
  have to_table (t : G) (out : t∉image (representative i) u v)
      (good : Free (exchange (image (representative i) u v) (u*a+v) t)) : listed i a (back t) := by
    have absent : back t∉representative i := fun h => out (mem_image.mpr ⟨_,h,recovers t⟩)
    apply (exchange_iff i ha absent).mp
    apply reflects (v:=v) hu
    rwa [←affine_exchange _ _ _ _ _ hu,recovers]
  have eq := unique_row i a _ (to_table y hy yes) _ (to_table z hz also)
  exact (recovers y).symm.trans ((congrArg (fun t => u*t+v) eq).trans (recovers z))

def completions (B : Finset G) : Finset G :=
  univ.filter (fun y => y∉B ∧ ∀ a d : G, d≠0 →
    ¬(a∈insert y B ∧ a+d∈insert y B ∧ a+2*d∈insert y B ∧ a+3*d∈insert y B))

theorem at_most_two {D : Finset G} (known : D∈family univ) {x : G} (hx : x∈D) :
    (completions (D.erase x)).card≤2 := by
  let C := completions (D.erase x)
  have outsider {y : G} (h : y∈C) (diff : y≠x) : y∉D :=
    fun yes => (mem_filter.mp h).2.1 (mem_erase.mpr ⟨diff,yes⟩)
  by_cases extra : ∃ y∈C, y≠x
  · obtain ⟨y,hy,ne⟩ := extra
    have sub : C⊆{x,y} := by
      intro z hz
      by_cases same : z=x
      · simp [same]
      · have yz := unique_swap known hx (outsider hz same) (outsider hy ne)
          (mem_filter.mp hz).2.2 (mem_filter.mp hy).2.2
        simp [yz]
    have sz := card_le_card sub
    simpa [C,ne.symm] using sz
  · have sub : C⊆{x} := by
      intro z h
      exact mem_singleton.mpr (not_ne_iff.mp (fun ne => extra ⟨z,h,ne⟩))
    exact (card_le_card sub).trans (by simp)

#print axioms from_shadow
#print axioms intersection_bound
#print axioms at_most_two
end Erdos142ThirtyShadow
