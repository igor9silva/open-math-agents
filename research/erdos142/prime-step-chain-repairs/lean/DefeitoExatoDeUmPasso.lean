import BordasDeUmPasso

/-! Exact additive distance to the family of transversals for a single
step. Distinct failed residue lines need distinct repairs. -/
namespace Erdos142StepFringes
open Finset
set_option maxHeartbeats 1800000

noncomputable def defects (p d t : ℕ) (H : Finset ℕ) : Finset ℕ := by
  classical
  exact (range d).filter (fun c => ¬(Centered p d t H c ∨ Paired p d t H c))

theorem mem_defects {p d t c H} : c∈defects p d t H ↔
    c<d ∧ ¬(Centered p d t H c ∨ Paired p d t H c) := by
  classical
  simp [defects]

theorem lines_mono {p d t c : ℕ} {A B : Finset ℕ} (sub : A⊆B)
    (ok : Centered p d t A c ∨ Paired p d t A c) : Centered p d t B c ∨ Paired p d t B c := by
  rcases ok with ⟨z,h,r,lo,hi⟩|⟨x,hx,y,hy,l,r,e,xr,yr,ord⟩
  · exact Or.inl ⟨z,sub h,r,lo,hi⟩
  · exact Or.inr ⟨x,sub hx,y,sub hy,l,r,e,xr,yr,ord⟩

theorem defects_project {p d t : ℕ} (hp : 0<p) (hd : 0<d) (ht : t≤p*d) {H J : Finset ℕ}
    (ok : HitsStep p d (p*d+t) (H∪J)) : defects p d t H ⊆ J.image (·%d) := by
  classical
  intro c hc
  obtain ⟨bound,fail⟩:=mem_defects.mp hc
  by_contra miss
  have old {x : ℕ} (h : x∈H∪J) (res : x%d=c) : x∈H := by
    rcases mem_union.mp h with h|h
    · exact h
    · exact False.elim (miss (mem_image.mpr ⟨x,h,res⟩))
  rcases (step_iff hp hd ht _).mp ok c bound with ⟨z,h,r,lo,hi⟩|⟨x,hx,y,hy,l,r,e,xr,yr,ord⟩
  · exact fail (Or.inl ⟨z,old h r,r,lo,hi⟩)
  · exact fail (Or.inr ⟨x,old hx xr,y,old hy yr,l,r,e,xr,yr,ord⟩)

theorem need_additions {p d t : ℕ} (hp : 0<p) (hd : 0<d) (ht : t≤p*d) {H J : Finset ℕ}
    (ok : HitsStep p d (p*d+t) (H∪J)) : (defects p d t H).card≤J.card :=
  (card_le_card (defects_project hp hd ht ok)).trans card_image_le

theorem sharp_additive_defect {p d t : ℕ} (hp : 0<p) (hd : 0<d) (room : t+d≤p*d)
    (H : Finset ℕ) :
    IsLeast {n : ℕ | ∃ J : Finset ℕ,Disjoint H J ∧ J⊆range (p*d+t) ∧
      J.card=n ∧ HitsStep p d (p*d+t) (H∪J)} (defects p d t H).card := by
  classical
  have width : (p-1)*d+d=p*d := by
    conv_rhs => rw [show p=(p-1)+1 by omega,Nat.add_mul,Nat.one_mul]
  let f (c : ℕ):=(p-1)*d+c
  let J:=(defects p d t H).image f
  have center {c : ℕ} (hc : c<d) : (f c)%d=c ∧ t≤f c ∧ f c<p*d := by
    dsimp [f]
    exact ⟨by simp [Nat.add_mod,Nat.mod_eq_of_lt hc],by omega,by omega⟩
  have card : J.card=(defects p d t H).card := by
    exact card_image_of_injective _ (fun a b h => Nat.add_left_cancel h)
  constructor
  · refine ⟨J,?_,?_,card,(step_iff hp hd (by omega) _).mpr ?_⟩
    · rw [disjoint_left]
      intro z hz hJ
      obtain ⟨c,hc,rfl⟩:=mem_image.mp hJ
      obtain ⟨lo,fail⟩:=mem_defects.mp hc
      exact fail (Or.inl ⟨_,hz,center lo⟩)
    · intro z hz
      obtain ⟨c,hc,rfl⟩:=mem_image.mp hz
      have := (center (mem_defects.mp hc).1).2.2
      exact mem_range.mpr (by omega)
    · intro c hc
      by_cases good : Centered p d t H c ∨ Paired p d t H c
      · exact lines_mono subset_union_left good
      · have member : f c∈J:=mem_image_of_mem f (mem_defects.mpr ⟨hc,good⟩)
        exact Or.inl ⟨_,mem_union_right _ member,center hc⟩
  · rintro n ⟨J,_,_,rfl,ok⟩
    exact need_additions hp hd (by omega) ok

theorem edit_obstruction {p d t s : ℕ} (hp : 0<p) (hd : 0<d) (ht : t≤p*d)
    {H H' : Finset ℕ} (ok : HitsStep p d (p*d+t) H') (budget : H'.card≤H.card+s) :
    2*(defects p d t H).card≤(H' \ H).card+(H \ H').card+s := by
  have sub : H'⊆H∪(H' \ H) := by
    intro x hx;by_cases h : x∈H
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have up : HitsStep p d (p*d+t) (H∪(H' \ H)) := by
    intro a ha;obtain ⟨i,hi,mem⟩:=ok a ha;exact ⟨i,hi,sub mem⟩
  have add:=need_additions hp hd ht up
  have a:=card_sdiff_add_card_inter H' H
  have b:=card_sdiff_add_card_inter H H'
  rw [inter_comm H H'] at b
  omega

#print axioms sharp_additive_defect
#print axioms edit_obstruction
end Erdos142StepFringes
