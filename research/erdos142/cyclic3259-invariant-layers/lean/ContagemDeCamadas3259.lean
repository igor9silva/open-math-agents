import DadosDosPares3259
import ContaOrbitasColoridas
import Mathlib.FieldTheory.Finite.Basic

/-! A full layer and two further nonempty colours reduce a possible seventh
orbit to a pair of incompatible or repeated power tags. -/
namespace Erdos142OrbitPairs
open Finset ThreeColourException ThreeColourException.FieldProgression
set_option maxRecDepth 60000
set_option maxHeartbeats 1800000
private instance : Fact (Nat.Prime 3259) := ⟨by decide +kernel⟩

def tagsAt (A : Finset (F×C)) (c : C) := univ.filter (fun t : F => (t,c)∈powerTags 181 A)
noncomputable def cubeRoots (y : F) := (Polynomial.nthRoots 3 y).toFinset

theorem mem_tagsAt {A : Finset (F×C)} {c : C} {t : F} :
    t∈tagsAt A c ↔ ∃ x : F, x≠0 ∧ (x,c)∈A ∧ x^181=t := by
  constructor
  · intro h
    have pair : (t,c)∈powerTags 181 A := (mem_filter.mp h).2
    obtain ⟨⟨x,d⟩,hit,eq⟩ := mem_image.mp pair
    have tag : x^181=t := congrArg Prod.fst eq
    have colour : d=c := congrArg Prod.snd eq
    subst d
    exact ⟨x,(mem_filter.mp hit).2,(mem_filter.mp hit).1,tag⟩
  · rintro ⟨x,nz,hit,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨(x,c),mem_filter.mpr ⟨hit,nz⟩,rfl⟩⟩

theorem cubeBound (y : F) : (cubeRoots y).card≤3 :=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 _)

theorem mem_cube {y t : F} : t∈cubeRoots y ↔ t^3=y :=
  Multiset.mem_toFinset.trans (Polynomial.mem_nthRoots (by decide : 0<3))

def OneCoset (S : F → C → Prop) : Prop :=
  ∀ c x y, x≠0 → y≠0 → S x c → S y c → x^543=y^543

def FullLayer (S : F → C → Prop) (r : F) (v : C) : Prop :=
  ∀ z : F, z^543=1 → S (r*z) v

def PairLaw (S : F → C → Prop) : Prop :=
  ∀ v r, r≠0 → FullLayer S r v → ∀ x y, x≠0 → y≠0 → S x (1+v) → S y (2+v) →
    x^543=r^543 ∧ y^543=r^543 ∧ x^181≠y^181

private theorem point_of_pos {A : Finset (F×C)} {c : C} (h : 0<(tagsAt A c).card) :
    ∃x:F, x≠0 ∧ (x,c)∈A := by
  obtain ⟨_,mem⟩ := card_pos.mp h
  obtain ⟨x,nz,yes,_⟩ := mem_tagsAt.mp mem
  exact ⟨x,nz,yes⟩

private theorem cover_cubes {A : Finset (F×C)} (h : OneCoset (fun z c=>(z,c)∈A))
    {v : C} {r : F} (nr : r≠0) (hr : (r,v)∈A) : tagsAt A v ⊆ cubeRoots (r^543) := by
  intro t ht
  obtain ⟨x,nx,yes,rfl⟩ := mem_tagsAt.mp ht
  apply mem_cube.mpr
  rw [←pow_mul]
  exact h _ _ _ nx nr yes hr

theorem three_per_layer {A : Finset (F×C)} (h : OneCoset (fun z c=>(z,c)∈A)) (v : C) :
    (tagsAt A v).card≤3 := by
  by_cases pos : 0<(tagsAt A v).card
  · obtain ⟨r,nr,hr⟩ := point_of_pos pos
    exact (card_le_card (cover_cubes h nr hr)).trans (cubeBound _)
  · omega

private theorem full_of_three {A : Finset (F×C)}
    (inv : ∀ c x y, (x,c)∈A → y^181=x^181 → (y,c)∈A)
    (h : OneCoset (fun z c=>(z,c)∈A)) {v : C} (three : (tagsAt A v).card=3) :
    ∃r:F, r≠0 ∧ FullLayer (fun z c=>(z,c)∈A) r v := by
  obtain ⟨r,nr,hr⟩ := point_of_pos (show 0<(tagsAt A v).card by omega)
  have eq : tagsAt A v=cubeRoots (r^543) := eq_of_subset_of_card_le (cover_cubes h nr hr)
    (by rw [three];exact cubeBound _)
  refine ⟨r,nr,?_⟩
  intro z hz
  have tag : (r*z)^181∈tagsAt A v := by
    rw [eq,mem_cube,←pow_mul,show 181*3=543 by decide,mul_pow,hz,mul_one]
  obtain ⟨x,_,yes,same⟩ := mem_tagsAt.mp tag
  exact inv v x (r*z) yes same.symm

private theorem shiftColors : ∀ v c : C, c=v ∨ c=1+v ∨ c=2+v := by decide +kernel

private theorem count_colors (A : Finset (F×C)) (v : C) :
    (powerTags 181 A).card≤(tagsAt A v).card+(tagsAt A (1+v)).card+(tagsAt A (2+v)).card := by
  let band (c : C) := tagsAt A c ×ˢ ({c}:Finset C)
  have cover : powerTags 181 A ⊆ band v ∪ band (1+v) ∪ band (2+v) := by
    rintro ⟨t,c⟩ hit
    have inside : (t,c)∈band c := mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hit⟩,mem_singleton_self _⟩
    rcases shiftColors v c with eq | eq | eq
    · exact mem_union_left _ (mem_union_left _ (eq ▸ inside))
    · exact mem_union_left _ (mem_union_right _ (eq ▸ inside))
    · exact mem_union_right _ (eq ▸ inside)
  have counts (c:C) : (band c).card=(tagsAt A c).card := by simp [band]
  calc
    _ ≤ (band v ∪ band (1+v) ∪ band (2+v)).card := card_le_card cover
    _ ≤ (band v ∪ band (1+v)).card + (band (2+v)).card := card_union_le _ _
    _ ≤ (band v).card + (band (1+v)).card + (band (2+v)).card :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ = _ := by simp only [counts]

/-- The large-support bound uses only one-colour concentration and the transportable
two-colour consequence of the finite obstruction table. -/
theorem six_of_pair_law (A : Finset (F×C))
    (inv : ∀ c x y, (x,c)∈A → y^181=x^181 → (y,c)∈A)
    (h : OneCoset (fun z c=>(z,c)∈A)) (across : PairLaw (fun z c=>(z,c)∈A)) :
    (powerTags 181 A).card≤6 := by
  by_contra! big
  have initial := count_colors A 0
  simp only [add_zero] at initial
  have limits := three_per_layer h
  have cases : (tagsAt A 0).card=3 ∨ (tagsAt A 1).card=3 ∨ (tagsAt A 2).card=3 := by
    have := limits 0; have := limits 1; have := limits 2
    omega
  obtain ⟨v,three⟩ : ∃ v:C, (tagsAt A v).card=3 := cases.elim (fun e=>⟨0,e⟩)
    (fun e=>e.elim (fun f=>⟨1,f⟩) (fun f=>⟨2,f⟩))
  obtain ⟨r,nr,full⟩ := full_of_three inv h three
  have all := count_colors A v
  have b1 := limits (1+v); have b2 := limits (2+v)
  obtain ⟨x,nx,hx⟩ := point_of_pos (show 0<(tagsAt A (1+v)).card by omega)
  obtain ⟨y,ny,hy⟩ := point_of_pos (show 0<(tagsAt A (2+v)).card by omega)
  have united : tagsAt A (1+v) ∪ tagsAt A (2+v) ⊆ cubeRoots (r^543) := by
    intro t ht
    rcases mem_union.mp ht with e | e
    · obtain ⟨a,na,ha,rfl⟩ := mem_tagsAt.mp e
      apply mem_cube.mpr
      rw [←pow_mul]
      exact (across v r nr full a y na ny ha hy).1
    · obtain ⟨a,na,ha,rfl⟩ := mem_tagsAt.mp e
      apply mem_cube.mpr
      rw [←pow_mul]
      exact (across v r nr full x a nx na hx ha).2.1
  have separate : Disjoint (tagsAt A (1+v)) (tagsAt A (2+v)) := by
    apply disjoint_left.mpr
    intro t tl tr
    obtain ⟨a,na,ha,ta⟩ := mem_tagsAt.mp tl
    obtain ⟨b,nb,hb,tb⟩ := mem_tagsAt.mp tr
    exact (across v r nr full a b na nb ha hb).2.2 (ta.trans tb.symm)
  have total := (card_le_card united).trans (cubeBound _)
  rw [card_union_of_disjoint separate] at total
  omega

theorem capacity_of_pair_law (A : Finset (F×C)) (safe : LiftFree (fun z c=>(z,c)∈A))
    (inv : ∀ c x y, (x,c)∈A → y^181=x^181 → (y,c)∈A)
    (h : OneCoset (fun z c=>(z,c)∈A)) (across : PairLaw (fun z c=>(z,c)∈A)) :
    A.card≤1088 := by
  have six := six_of_pair_law A inv h across
  have bound := card_le_powerTags (n:=181) (by decide) A safe
  omega

#print axioms six_of_pair_law
#print axioms capacity_of_pair_law
end Erdos142OrbitPairs
