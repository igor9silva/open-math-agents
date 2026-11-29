import GrauTrocas101

/-! The entire thirty-point shadow of the verified family, counted by its extension
multiplicities. No completeness of a global search is needed. -/
namespace Erdos142ShadowCount
open Finset Erdos142Reduction Erdos142Classes Erdos142ClassOrbits Erdos142Exchanges
  Erdos142ThirtyShadow Erdos142MoveCounts
open scoped BigOperators
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

attribute [local irreducible] Erdos142ClassOrbits.family

abbrev Entry := Sigma (fun _ : Finset G => G)
def occurrences : Finset Entry := (family univ).sigma id
def remove (p : Entry) := p.1.erase p.2
def shadow := occurrences.image remove
def parents (B : Finset G) := occurrences.filter (fun p => remove p=B)
def double := shadow.filter (fun B => (completions B).card=2)
def single := shadow.filter (fun B => (completions B).card=1)

private theorem known_good {D : Finset G} (h : D∈family univ) : Free D := by
  obtain ⟨i,_,u,v,hu,rfl⟩ := mem_family.mp h
  exact (preserves (Erdos142Classes.free i) (u,v) hu).2

private theorem shadow_data {B : Finset G} (h : B∈shadow) :
    ∃ D∈family univ, ∃ x∈D, D.erase x=B := by
  obtain ⟨⟨D,x⟩,hd,eq⟩ := mem_image.mp h
  obtain ⟨known,inside⟩ := mem_sigma.mp hd
  exact ⟨D,known,x,inside,eq⟩

theorem parent_count {B : Finset G} (h : B∈shadow) : (parents B).card=(completions B).card := by
  obtain ⟨D,known,x,hx,e⟩ := shadow_data h
  have size : B.card=30 := by
    rw [←e,card_erase_of_mem hx,known_size known]
  have subset : B⊆D := e ▸ erase_subset _ _
  have lift {p : Entry} (hp : p∈parents B) : insert p.2 B=p.1 := by
    obtain ⟨dom,eq⟩ := mem_filter.mp hp
    have hx : p.2 ∈ p.1 := (mem_sigma.mp dom).2
    change p.1.erase p.2 = B at eq
    rw [←eq,insert_erase hx]
  have inj : Set.InjOn (fun p : Entry => p.2) (parents B) := by
    rintro ⟨A,y⟩ ha ⟨C,z⟩ hc eq
    change y=z at eq
    subst z
    have ea := lift ha
    have ec := lift hc
    change insert y B=A at ea
    change insert y B=C at ec
    subst A
    subst C
    rfl
  have image_eq : (parents B).image (fun p : Entry => p.2)=completions B := by
    ext y
    constructor
    · rintro h
      obtain ⟨⟨A,z⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨dom,eq⟩ := mem_filter.mp hp
      have hg := known_good (mem_sigma.mp dom).1
      have back := lift hp
      change insert z B=A at back
      change A.erase z=B at eq
      exact mem_filter.mpr ⟨mem_univ _,by rw [←eq]; exact notMem_erase _ _,back.symm ▸ hg⟩
    · intro hy
      obtain ⟨outside,free⟩ := (mem_filter.mp hy).2
      have card : (insert y B).card=31 := by rw [card_insert_of_notMem outside,size]
      have mem := from_shadow known size subset (subset_insert y B) free card.ge
      apply mem_image.mpr
      refine ⟨⟨insert y B,y⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨mem,mem_insert_self _ _⟩,erase_insert outside⟩,rfl⟩
  rw [←image_eq,card_image_of_injOn inj]

private theorem alone_or_two {B : Finset G} (h : B∈shadow) :
    (completions B).card=1 ∨ (completions B).card=2 := by
  obtain ⟨D,known,x,hx,rfl⟩ := shadow_data h
  have bound := at_most_two known hx
  have good := known_good known
  have inside : x∈completions (D.erase x) :=
    mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,by rwa [insert_erase hx]⟩
  have pos := card_pos.mpr ⟨_,inside⟩
  omega

private theorem extends_iff {D : Finset G} (known : D∈family univ) {x : G} (hx : x∈D) :
    x∈movable D ↔ (completions (D.erase x)).card=2 := by
  let C := completions (D.erase x)
  have first : x∈C := mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,
    by rw [insert_erase hx]; exact known_good known⟩
  have bound : C.card≤2 := at_most_two known hx
  constructor
  · rintro h
    obtain ⟨⟨a,y⟩,hp,eq⟩ := mem_image.mp h
    change a=x at eq
    subst a
    obtain ⟨_,out,free⟩ := mem_moves.mp hp
    have ne : x≠y := fun e => out (e ▸ hx)
    have extra : y∈C := mem_filter.mpr ⟨mem_univ _,fun hy => out (mem_of_mem_erase hy),free⟩
    have two : 1<C.card := one_lt_card.mpr ⟨x,first,y,extra,ne⟩
    exact le_antisymm bound two
  · intro two
    have pair := one_lt_card.mp (show 1<C.card by change 1<(completions (D.erase x)).card; omega)
    obtain ⟨b,hb,c,hc,bc⟩ := pair
    obtain ⟨y,hy,ne⟩ : ∃ y∈C, y≠x := by
      by_cases e : b=x
      · exact ⟨c,hc,e ▸ bc.symm⟩
      · exact ⟨b,hb,e⟩
    obtain ⟨miss,good⟩ := (mem_filter.mp hy).2
    exact mem_image.mpr ⟨(x,y),mem_moves.mpr ⟨hx,fun h => miss (mem_erase.mpr ⟨ne,h⟩),good⟩,rfl⟩

private theorem filter_double :
    occurrences.filter (fun p => remove p∈double)=(family univ).sigma movable := by
  ext p
  constructor
  · intro h
    obtain ⟨dom,hd⟩ := mem_filter.mp h
    obtain ⟨known,hx⟩ := mem_sigma.mp dom
    exact mem_sigma.mpr ⟨known,(extends_iff known hx).mpr (mem_filter.mp hd).2⟩
  · intro h
    obtain ⟨known,mv⟩ := mem_sigma.mp h
    obtain ⟨⟨x,y⟩,hp,eq⟩ := mem_image.mp mv
    change x=p.2 at eq
    have hx : p.2∈p.1 := eq ▸ (mem_moves.mp hp).1
    have dom : p∈occurrences := mem_sigma.mpr ⟨known,hx⟩
    exact mem_filter.mpr ⟨dom,mem_filter.mpr ⟨mem_image.mpr ⟨_,dom,rfl⟩,(extends_iff known hx).mp mv⟩⟩

theorem double_count : double.card=121200 := by
  have sum := sum_card_fiberwise_eq_card_filter occurrences double remove
  rw [filter_double,card_sigma] at sum
  have right : (∑ D∈family univ, (movable D).card)=242400 :=
    (sum_congr rfl (fun _ h => movable_card h)).trans directed_count
  rw [right] at sum
  have left : (∑ B∈double, (parents B).card)=double.card*2 := by
    apply sum_const_nat
    intro B h
    obtain ⟨hs,two⟩ := mem_filter.mp h
    exact (parent_count hs).trans two
  change (∑ B∈double, (parents B).card)=242400 at sum
  omega

private theorem count_bins (a b : ℕ) (total : a*1+b*2=5009600) (twice : b=121200) :
    a=4767200 ∧ a+b=4888400 := by omega

private theorem occurrences_count : occurrences.card=5009600 := by
  rw [occurrences,card_sigma]
  simp only [id_eq]
  rw [sum_const_nat (fun _ h => known_size h),card_family]
  decide

private theorem partition_count {α : Type*} [DecidableEq α] (S : Finset α) (w : α→ℕ)
    (one_two : ∀ x∈S, w x=1 ∨ w x=2)
    (total : (∑ x∈S, w x)=5009600) (twice : (S.filter (fun x => w x=2)).card=121200) :
    (S.filter (fun x => w x=1)).card=4767200 ∧ S.card=4888400 := by
  let s := S.filter (fun x => w x=1)
  let d := S.filter (fun x => w x=2)
  have part : s∪d=S := by
    ext x
    simp only [s,d,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (one_two x h).elim (fun v => Or.inl ⟨h,v⟩) (fun v => Or.inr ⟨h,v⟩)⟩
  have disj : Disjoint s d := by
    apply disjoint_left.mpr
    intro x a b
    have p : w x=1 := (mem_filter.mp a).2
    have q : w x=2 := (mem_filter.mp b).2
    omega
  have one : (∑ x∈s, w x)=s.card*1 := sum_const_nat (fun _ h => (mem_filter.mp h).2)
  have two : (∑ x∈d, w x)=d.card*2 := sum_const_nat (fun _ h => (mem_filter.mp h).2)
  rw [←part,sum_union disj,one,two] at total
  have counts := count_bins s.card d.card total twice
  exact ⟨counts.1,(congrArg card part).symm.trans ((card_union_of_disjoint disj).trans counts.2)⟩

theorem shadow_count : single.card=4767200 ∧ shadow.card=4888400 := by
  apply partition_count shadow (fun B => (completions B).card) (fun _ h => alone_or_two h) _ double_count
  have incidence := (card_eq_sum_card_fiberwise (s:=occurrences) (t:=shadow) (f:=remove)
    (fun p hp => mem_image.mpr ⟨p,hp,rfl⟩)).symm
  change (∑ B∈shadow, (parents B).card)=occurrences.card at incidence
  exact (sum_congr rfl (fun _ h => (parent_count h).symm)).trans (incidence.trans occurrences_count)

#print axioms double_count
#print axioms shadow_count
end Erdos142ShadowCount
