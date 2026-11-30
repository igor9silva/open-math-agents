import Mathlib.Data.Finset.Card

/-! Exchanges of a prescribed number of sites in a finite hypergraph. -/
namespace Erdos142Exchange
open Finset
variable {α : Type*} [DecidableEq α]

def FreeOf (edges : Finset (Finset α)) (A : Finset α) : Prop := ∀ e∈edges, ¬e⊆A

/-- Every edge supported after the additions must lose some old site. -/
def Hits (edges : Finset (Finset α)) (base added removed : Finset α) : Prop :=
  ∀ e∈edges,e⊆base∪added → ∃ x∈e,x∈removed

theorem repair_iff_hits {E : Finset (Finset α)} {B Y D : Finset α}
    (sub : D⊆B) (sep : Disjoint B Y) :
    FreeOf E ((B\D)∪Y) ↔ Hits E B Y D := by
  constructor
  · intro free e he fit
    by_contra! bad
    apply free e he
    intro x hx
    rcases mem_union.mp (fit hx) with hb|hy
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,bad x hx⟩)
    · exact mem_union_right _ hy
  · intro hits e he contained
    have fit : e⊆B∪Y := fun _ hx => by
      rcases mem_union.mp (contained hx) with hb|hy
      · exact mem_union_left _ (mem_sdiff.mp hb).1
      · exact mem_union_right _ hy
    obtain ⟨x,hx,hole⟩:=hits e he fit
    rcases mem_union.mp (contained hx) with hb|hy
    · exact (mem_sdiff.mp hb).2 hole
    · exact disjoint_left.mp sep (sub hole) hy

/-- An exact exchange sphere can be checked by a hitting-set problem with
an upper budget on the deletions. Superfluous deletions can be filled in. -/
theorem sphere_iff {E : Finset (Finset α)} {U B : Finset α} (inside : B⊆U)
    {t : ℕ} (budget : t≤B.card) :
    (∃ A⊆U,A.card=B.card ∧ (A\B).card=t ∧ FreeOf E A) ↔
    ∃ Y⊆U\B,Y.card=t ∧ ∃ D⊆B,D.card≤t ∧ Hits E B Y D := by
  constructor
  · rintro ⟨A,space,same,distance,free⟩
    let Y := A\B
    let D := B\A
    have dsub : D⊆B := sdiff_subset
    have ysub : Y⊆U\B := by
      intro x hx
      exact mem_sdiff.mpr ⟨space (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have apart : Disjoint B Y := disjoint_left.mpr fun _ hb hy => (mem_sdiff.mp hy).2 hb
    have form : (B\D)∪Y=A := by
      ext x
      simp only [D,Y,mem_union,mem_sdiff]
      tauto
    have amount : D.card=t := (card_sdiff_comm same.symm).trans distance
    exact ⟨Y,ysub,distance,D,dsub,amount.le,(repair_iff_hits dsub apart).mp (form.symm ▸ free)⟩
  · rintro ⟨Y,ysub,ysize,D,sub,atMost,hits⟩
    obtain ⟨D',more,sub',exactSize⟩:=exists_subsuperset_card_eq sub atMost budget
    have hY {x : α} (hx : x∈Y) := mem_sdiff.mp (ysub hx)
    have apart : Disjoint B Y := disjoint_left.mpr fun _ hb hy => (hY hy).2 hb
    have apart' : Disjoint (B\D') Y := apart.mono_left sdiff_subset
    have hits' : Hits E B Y D' := by
      intro e he fit
      obtain ⟨x,hx,hd⟩:=hits e he fit
      exact ⟨x,hx,more hd⟩
    refine ⟨(B\D')∪Y,union_subset (sdiff_subset.trans inside) (fun _ hx => (hY hx).1),?_,?_,
      (repair_iff_hits sub' apart).mpr hits'⟩
    · rw [card_union_of_disjoint apart',card_sdiff_of_subset sub',exactSize,ysize]
      exact Nat.sub_add_cancel budget
    · have diff : ((B\D')∪Y)\B=Y := by
        ext x
        simp only [mem_sdiff,mem_union]
        have dis : x∈Y → x∉B := fun hx => (hY hx).2
        tauto
      rw [diff,ysize]

#print axioms sphere_iff
end Erdos142Exchange
