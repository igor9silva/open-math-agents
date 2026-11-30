import ReparoExatoPorCadeias

/-! Repair many retained points of one residue class simultaneously for an
arbitrary coprime step, even when they lie on different progression lines. -/
namespace Erdos142ChainRepair
open Finset
set_option maxHeartbeats 1600000

def stepBlocks (t : ℕ) (X : Finset ℕ) := X ∪ X.image (fun x => x+t)
def stepEnds (t : ℕ) (X : Finset ℕ) := X.filter (fun x => x+t∉X)

theorem count_step_blocks (t : ℕ) (J : Finset ℕ) : (stepBlocks t J).card=J.card+(stepEnds t J).card := by
  have split : stepBlocks t J=J ∪ (stepEnds t J).image (fun j => j+t) := by
    ext k
    constructor
    · intro hk
      rcases mem_union.mp hk with h|h
      · exact mem_union_left _ h
      · obtain ⟨j,hj,rfl⟩:=mem_image.mp h
        by_cases inside : j+t∈J
        · exact mem_union_left _ inside
        · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hj,inside⟩))
    · intro hk
      rcases mem_union.mp hk with h|h
      · exact mem_union_left _ h
      · obtain ⟨j,hj,rfl⟩:=mem_image.mp h
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hj).1)
  have sep : Disjoint J ((stepEnds t J).image (fun j => j+t)) := by
    refine disjoint_left.mpr ?_
    intro k hk hm
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hm
    exact (mem_filter.mp hj).2 hk
  rw [split,card_union_of_disjoint sep,card_image_of_injective _ (fun i j h => by omega)]

def SameColumn (p : ℕ) (X : Finset ℕ) := ∀ x∈X,∀ y∈X, Nat.ModEq p x y

def OrbitRepairs (p d N : ℕ) (X H : Finset ℕ) : Prop :=
  Disjoint X H ∧ ∀ x∈X,∀ s : ℕ,1 ≤ s → s+(p-1)*d ≤ N →
    (∃ i < p,s+i*d=x) → ∃ j < p,s+j*d∈H

def orbitSites (p d N : ℕ) (X : Finset ℕ) (u : ℕ→ℕ) :=
  ((stepBlocks (p*d) X).image (fun b => b-u b*d)).filter (fun y => y∈Icc 1 N)

theorem one_column_blocks {p d : ℕ} {X : Finset ℕ} (same : SameColumn p X) :
    SameColumn p (stepBlocks (p*d) X) := by
  have witness {b : ℕ} (hb : b∈stepBlocks (p*d) X) : ∃ x∈X,Nat.ModEq p b x := by
    rcases mem_union.mp hb with old|newSite
    · exact ⟨_,old,Nat.ModEq.rfl⟩
    · obtain ⟨x,hx,rfl⟩:=mem_image.mp newSite
      exact ⟨x,hx,by change (x+p*d)%p=x%p;simp⟩
  intro b hb c hc
  obtain ⟨x,hx,bx⟩:=witness hb
  obtain ⟨y,hy,cy⟩:=witness hc
  exact bx.trans ((same _ hx _ hy).trans cy.symm)

private theorem decode_offset {p d y i j : ℕ} (cop : Nat.Coprime p d)
    (ip : i < p) (jp : j < p) (same : Nat.ModEq p (y+i*d) (y+j*d)) : i=j :=
  (Nat.ModEq.cancel_right_of_coprime cop (Nat.ModEq.add_left_cancel' y same)).eq_of_lt_of_lt ip jp

theorem orbit_covers {p d N : ℕ} (hp : 2 ≤ p) (cop : Nat.Coprime p d)
    {X : Finset ℕ} (same : SameColumn p X) {u : ℕ→ℕ}
    (bounds : ∀ b∈stepBlocks (p*d) X,0 < u b ∧ u b < p)
    (weak : ∀ x∈X,u x ≤ u (x+p*d)) : OrbitRepairs p d N X (orbitSites p d N X u) := by
  have marks:=one_column_blocks (d:=d) same
  constructor
  · apply disjoint_left.mpr
    intro y hy hole
    obtain ⟨member,within⟩:=mem_filter.mp hole
    obtain ⟨b,hb,eq⟩:=mem_image.mp member
    have pos:0 < y := (mem_Icc.mp within).1
    have len:=bounds b hb
    have zero : u b=0 := by
      apply decode_offset (y:=y) cop len.2 (by omega)
      have id : y+u b*d=b := by omega
      simpa only [id,Nat.zero_mul,Nat.add_zero] using marks b hb y (mem_union_left _ hy)
    omega
  · intro x hx s start last through
    obtain ⟨i,ip,atX⟩:=through
    have left : x∈stepBlocks (p*d) X := mem_union_left _ hx
    have right : x+p*d∈stepBlocks (p*d) X := mem_union_right _ (mem_image_of_mem _ hx)
    have l:=bounds x left
    have r:=bounds (x+p*d) right
    have step:=weak x hx
    have addHole (b j : ℕ) (hb : b∈stepBlocks (p*d) X) (jp : j < p) (eq : s+j*d+u b*d=b) :
        ∃ k < p,s+k*d∈orbitSites p d N X u := by
      have lastHit:=Nat.mul_le_mul_right d (show j ≤ p-1 by omega)
      exact ⟨j,jp,mem_filter.mpr ⟨mem_image.mpr ⟨b,hb,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩⟩
    by_cases enough : u x ≤ i
    · apply addHole x (i-u x) left (by omega)
      rw [Nat.add_assoc,←Nat.add_mul,show i-u x+u x=i by omega]
      exact atX
    · apply addHole (x+p*d) (i+(p-u (x+p*d))) right (by omega)
      rw [Nat.add_assoc,←Nat.add_mul,show i+(p-u (x+p*d))+u (x+p*d)=i+p by omega,Nat.add_mul,←Nat.add_assoc,atX]

theorem forced_orbit_block {p d N : ℕ} (hp : 2 ≤ p) {X H : Finset ℕ}
    (room : ∀ x∈X,(p-1)*d < x ∧ x+(p-1)*d ≤ N) (hit : OrbitRepairs p d N X H)
    {b : ℕ} (hb : b∈stepBlocks (p*d) X) : ∃ y∈H,∃ t,0 < t ∧ t < p ∧ y+t*d=b := by
  rcases mem_union.mp hb with hx|shifted
  · have space:=room b hx
    let s:=b-(p-1)*d
    have id : s+(p-1)*d=b := by dsimp [s];omega
    obtain ⟨i,ip,hy⟩:=hit.2 b hx s (by dsimp [s];omega) (by omega) ⟨p-1,by omega,id⟩
    have ne : i≠p-1 := by
      rintro rfl
      exact disjoint_left.mp hit.1 hx (id ▸ hy)
    refine ⟨s+i*d,hy,p-1-i,by omega,by omega,?_⟩
    rw [Nat.add_assoc,←Nat.add_mul,show i+(p-1-i)=p-1 by omega,id]
  · obtain ⟨x,hx,rfl⟩:=mem_image.mp shifted
    have space:=room x hx
    obtain ⟨i,ip,hy⟩:=hit.2 x hx x (by omega) space.2 ⟨0,by omega,by simp⟩
    have pos : i≠0 := by
      rintro rfl
      exact disjoint_left.mp hit.1 hx (by simpa only [Nat.zero_mul,Nat.add_zero] using hy)
    refine ⟨x+i*d,hy,p-i,by omega,by omega,?_⟩
    rw [Nat.add_assoc,←Nat.add_mul,show i+(p-i)=p by omega]

theorem orbit_lower {p d N : ℕ} (hp : 2 ≤ p) (cop : Nat.Coprime p d) {X H : Finset ℕ}
    (same : SameColumn p X) (room : ∀ x∈X,(p-1)*d < x ∧ x+(p-1)*d ≤ N)
    (hit : OrbitRepairs p d N X H) : X.card+(stepEnds (p*d) X).card ≤ H.card := by
  classical
  let B:=stepBlocks (p*d) X
  let f (b : ℕ) := if h:b∈B then Classical.choose (forced_orbit_block hp room hit h) else 0
  have good (b : ℕ) (h : b∈B) : f b∈H ∧ ∃ t,0 < t ∧ t < p ∧ f b+t*d=b := by
    simpa only [f,dif_pos h] using Classical.choose_spec (forced_orbit_block hp room hit h)
  rw [←count_step_blocks]
  apply card_le_card_of_injOn f (fun b hb => (good b hb).1)
  intro b hb c hc eq
  obtain ⟨i,_,ip,bi⟩:=(good b hb).2
  obtain ⟨j,_,jp,cj⟩:=(good c hc).2
  rw [←eq] at cj
  have sameIndex : i=j := by
    apply decode_offset cop ip jp (y:=f b)
    rw [bi,cj]
    exact one_column_blocks same b hb c hc
  rw [sameIndex] at bi
  exact bi.symm.trans cj

/-- At an interior collection of retained sites in a common residue class,
the exact cost for step d is one per site plus one per chain under x ↦ x+pd.
The holes can all use one offset. -/
theorem exact_orbit_cost {p d N : ℕ} (hp : 2 ≤ p) (cop : Nat.Coprime p d) (X : Finset ℕ)
    (same : SameColumn p X) (room : ∀ x∈X,(p-1)*d < x ∧ x+(p-1)*d ≤ N)
    {h : ℕ} (pos : 0 < h) (small : h < p) :
    let Y:=orbitSites p d N X (fun _ => h)
    OrbitRepairs p d N X Y ∧ Y.card=X.card+(stepEnds (p*d) X).card ∧
    ∀ H,OrbitRepairs p d N X H → Y.card ≤ H.card := by
  dsimp only
  have covers:=orbit_covers (N:=N) hp cop same (u:=fun _ => h) (fun _ _ => ⟨pos,small⟩) (fun _ _ => le_rfl)
  have upper : (orbitSites p d N X (fun _ => h)).card≤(stepBlocks (p*d) X).card :=
    card_filter_le _ _ |>.trans card_image_le
  rw [count_step_blocks] at upper
  have size:=le_antisymm upper (orbit_lower hp cop same room covers)
  exact ⟨covers,size,fun H yes => size ▸ orbit_lower hp cop same room yes⟩

#print axioms orbit_covers
#print axioms exact_orbit_cost
end Erdos142ChainRepair
