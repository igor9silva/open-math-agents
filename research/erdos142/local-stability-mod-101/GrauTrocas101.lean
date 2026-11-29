import Sombra30101

/-! Count directed one-point exchanges without enumerating all 161,600 labelled sets. -/
namespace Erdos142MoveCounts
open Finset Erdos142Reduction Erdos142Classes Erdos142Moments Erdos142ClassOrbits
  Erdos142Exchanges Erdos142ExchangeData Erdos142Rigidity Erdos142ThirtyShadow
open scoped BigOperators
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
private instance (A : Finset G) : Decidable (Free A) := by unfold Free; infer_instance

def moves (D : Finset G) : Finset (G × G) :=
  (D ×ˢ (univ \ D)).filter (fun p => Free (exchange D p.1 p.2))

theorem mem_moves {D : Finset G} {p : G × G} : p∈moves D ↔ p.1∈D ∧ p.2∉D ∧ Free (exchange D p.1 p.2) := by
  simp [moves,and_assoc]

private def rowPairs (i : Fin 16) : Finset (G × G) :=
  ((row i).map (fun m => (m.x,m.y))).toFinset

private theorem row_valid : ∀ i : Fin 16, (rowPairs i).card=(row i).length ∧
    ∀ m∈row i, m.x∈representative i ∧ m.y∉representative i := by decide +kernel

theorem size_rep (i : Fin 16) : (moves (representative i)).card=(row i).length := by
  have eq : moves (representative i)=rowPairs i := by
    ext ⟨x,y⟩
    rw [mem_moves]
    change (_ ∧ _ ∧ _) ↔ (x,y)∈((row i).map (fun m => (m.x,m.y))).toFinset
    rw [List.mem_toFinset]
    constructor
    · rintro ⟨hx,hy,h⟩
      exact (exchange_iff i hx hy).mp h
    · intro h
      obtain ⟨m,hm,eq⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨old,fresh⟩ := (row_valid i).2 m hm
      exact ⟨old,fresh,(exchange_iff i old fresh).mpr h⟩
  exact eq ▸ (row_valid i).1

theorem size_image (D : Finset G) (u v : G) (hu : u≠0) :
    (moves (image D u v)).card=(moves D).card := by
  let e : G ≃ G := (Equiv.mulLeft₀ u hu).trans (Equiv.addRight v)
  have apply_e (x : G) : e x=u*x+v := rfl
  have member {x : G} : u*x+v∈image D u v ↔ x∈D := by
    change e x∈D.image e ↔ _
    constructor
    · intro h
      obtain ⟨y,hy,eq⟩ := mem_image.mp h
      exact e.injective eq ▸ hy
    · exact fun h => mem_image.mpr ⟨x,h,rfl⟩
  have eq : moves (image D u v)=(moves D).map (e.prodCongr e).toEmbedding := by
    ext p
    obtain ⟨⟨x,y⟩,rfl⟩ := (e.prodCongr e).surjective p
    rw [mem_map_equiv,Equiv.symm_apply_apply]
    simp only [mem_moves,Equiv.prodCongr_apply,Prod.map_apply,apply_e,member,affine_exchange _ _ _ _ _ hu]
    exact and_congr_right (fun _ => and_congr_right (fun _ =>
      ⟨reflects hu,fun free => (preserves free (u,v) hu).2⟩))
  rw [eq,card_map]

def orbit (i : Fin 16) := family {i}

theorem in_orbit {i : Fin 16} {D : Finset G} : D∈orbit i ↔
    ∃ u v : G, u≠0 ∧ image (representative i) u v=D := by simp [orbit,mem_family]

theorem partition : family univ=univ.biUnion orbit := by
  ext D
  simp only [mem_family,mem_univ,true_and,mem_biUnion,in_orbit]

theorem disjoint : (↑(univ : Finset (Fin 16)) : Set (Fin 16)).PairwiseDisjoint orbit := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro D hi hj
  obtain ⟨u,v,hu,ha⟩ := in_orbit.mp hi
  obtain ⟨a,b,hn,hb⟩ := in_orbit.mp hj
  exact ne (independent hu hn (ha.trans hb.symm))

theorem orbit_size (i : Fin 16) : (orbit i).card=10100 := by simp [orbit,card_family]

theorem directed_count : ∑ D∈family univ, (moves D).card=242400 := by
  rw [partition,sum_biUnion disjoint]
  have each (i : Fin 16) : (∑ D∈orbit i, (moves D).card)=10100*(row i).length := by
    rw [←orbit_size i]
    apply sum_const_nat
    intro D h
    obtain ⟨u,v,hu,rfl⟩ := in_orbit.mp h
    exact (size_image _ _ _ hu).trans (size_rep i)
  simp only [each]
  decide +kernel

def movable (D : Finset G) := (moves D).image Prod.fst

theorem movable_card {D : Finset G} (known : D∈family univ) : (movable D).card=(moves D).card := by
  apply card_image_of_injOn
  rintro ⟨x,y⟩ hp ⟨z,t⟩ hq eq
  change x=z at eq
  subst z
  obtain ⟨hx,hy,yes⟩ := mem_moves.mp hp
  obtain ⟨_,ht,other⟩ := mem_moves.mp hq
  exact Prod.ext rfl (unique_swap known hx hy ht yes other)

#print axioms directed_count
#print axioms movable_card
end Erdos142MoveCounts
