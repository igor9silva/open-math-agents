import Mathlib

/-! Disjoint selection for a finite family of integer row intervals.
For long windows the fixed term in 555tery's diagonal charge is absorbed
by the window length, so only the total surplus needs to be counted. -/
namespace Erdos142RowCover
open Finset
set_option maxHeartbeats 2200000

abbrev Interval := ℕ×ℕ
def rows (w : Interval) := Ico w.1 (w.1+w.2)

theorem disjoint_selection (W : Finset Interval) (positive : ∀ w∈W,0 < w.2) :
    ∃ S⊆W,(∀ i∈S,∀ k∈S,i≠k → Disjoint (rows i) (rows k)) ∧
      (W.biUnion rows).card ≤ 3*∑ w∈S,w.2 := by
  classical
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl|nonempty
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨t,tW,largest⟩ := exists_max_image W Prod.snd nonempty
    let V := W.filter (fun w => Disjoint (rows t) (rows w))
    have sub : V⊆W := filter_subset ..
    have tV : t∉V := by
      intro h
      have dis := (mem_filter.mp h).2
      have tt : t.1∈rows t := mem_Ico.mpr ⟨le_rfl,by have := positive t tW;omega⟩
      exact disjoint_left.mp dis tt tt
    have strict : V⊂W := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => tV (eq ▸ tW)⟩
    obtain ⟨S,sV,pair,fee⟩ := ih V strict (fun w hw => positive w (sub hw))
    have tS : t∉S := fun h => tV (sV h)
    refine ⟨insert t S,insert_subset tW (sV.trans sub),?_,?_⟩
    · intro i hi k hk ne
      rcases mem_insert.mp hi with rfl|mi <;> rcases mem_insert.mp hk with rfl|mk
      · exact False.elim (ne rfl)
      · exact (mem_filter.mp (sV mk)).2
      · exact (mem_filter.mp (sV mi)).2.symm
      · exact pair _ mi _ mk ne
    · let wide := Ico (t.1-t.2) (t.1+2*t.2)
      have contained : W.biUnion rows ⊆ V.biUnion rows ∪ wide := by
        intro x hx
        obtain ⟨w,hw,xw⟩ := mem_biUnion.mp hx
        by_cases free : Disjoint (rows t) (rows w)
        · exact mem_union_left _ (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨hw,free⟩,xw⟩)
        · obtain ⟨y,yt,yw⟩ := Finset.not_disjoint_iff.mp free
          have ht := mem_Ico.mp yt
          have hwy := mem_Ico.mp yw
          have hwx := mem_Ico.mp xw
          have limit := largest w hw
          exact mem_union_right _ (mem_Ico.mpr ⟨by omega,by omega⟩)
      have cost := (card_le_card contained).trans (card_union_le ..)
      have len : wide.card ≤ 3*t.2 := by simp only [wide,Nat.card_Ico];omega
      rw [sum_insert tS]
      omega

theorem charge_union (W : Finset Interval) (e : ℕ → ℕ) (R K : ℕ)
    (positive : ∀ w∈W,0 < w.2) (inside : ∀ w∈W,rows w ⊆ range R)
    (charge : ∀ w∈W,w.2 ≤ K*∑ i∈rows w,e i) :
    (W.biUnion rows).card ≤ 3*K*∑ i∈range R,e i := by
  classical
  obtain ⟨S,sub,apart,size⟩ := disjoint_selection W positive
  have local_ := sum_le_sum (s:=S) (fun w hw => charge w (sub hw))
  rw [←mul_sum] at local_
  have no : (S:Set Interval).PairwiseDisjoint rows := by
    intro i hi k hk ne;exact apart i hi k hk ne
  have total := sum_biUnion no (f:=e)
  have inc : S.biUnion rows ⊆ range R := by
    intro i hi;obtain ⟨w,hw,m⟩ := mem_biUnion.mp hi;exact inside w (sub hw) m
  have all_ := sum_le_sum_of_subset_of_nonneg (f:=e) inc (fun _ _ _ => Nat.zero_le _)
  rw [total] at all_
  exact size.trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 3 (local_.trans (Nat.mul_le_mul_left K all_)))

#print axioms charge_union
end Erdos142RowCover
