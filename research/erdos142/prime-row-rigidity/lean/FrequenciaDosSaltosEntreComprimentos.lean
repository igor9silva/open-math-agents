import ComprimentosConsecutivos

/-! A bounded consecutive-length gap at N forces some growth of r_k
among the preceding 2t positions. Each increase is counted at most 2t
times. The resulting bound holds for every finite N. -/
namespace Erdos142Adjacent
open Finset Erdos142Seven
set_option maxHeartbeats 2100000

noncomputable def shortGaps (k m X : ℕ) := (range X).filter (fun n => r (k+1) n < r k n+m)
noncomputable def rises (k X : ℕ) := (range X).filter (fun n => r k n < r k (n+1))

theorem count_rises (k X : ℕ) : (rises k X).card ≤ r k X := by
  induction X with
  | zero => simp [rises]
  | succ X ih =>
    have mono : r k X ≤ r k (X+1) := ProgressionProduct.maxCard_monotone k (Nat.le_succ X)
    by_cases jump : r k X < r k (X+1)
    · have out : X∉rises k X := by simp [rises]
      simpa only [rises,range_add_one,filter_insert,if_pos jump,
        card_insert_of_notMem (show X∉((range X).filter (fun n => r k n < r k (n+1))) from out)] using (show (rises k X).card+1 ≤ r k (X+1) by omega)
    · simpa only [rises,range_add_one,filter_insert,if_neg jump] using ih.trans mono

private theorem intervening {f : ℕ → ℕ} {a b : ℕ} (ab : a ≤ b) (high : f a < f b) :
    ∃ i,a ≤ i ∧ i < b ∧ f i < f (i+1) := by
  induction b,ab using Nat.le_induction with
  | base => omega
  | succ n an ih =>
    by_cases earlier : f a < f n
    · obtain ⟨i,lo,hi,jump⟩:=ih earlier
      exact ⟨i,lo,by omega,jump⟩
    · exact ⟨n,an,by omega,by omega⟩

theorem count_short_gaps {k m t : ℕ} (hk : 1 < k) (tail : m ≤ r (k+1) t) (X : ℕ) :
    (shortGaps k m X).card ≤ 2*t*(1+r k X) := by
  classical
  let J:=rises k X
  let I (i : ℕ):=Ioc i (i+2*t)
  have cover : shortGaps k m X ⊆ range (2*t) ∪ J.biUnion I := by
    intro n hn
    obtain ⟨domain,gap⟩:=mem_filter.mp hn
    have nX := mem_range.mp domain
    by_cases early : n < 2*t
    · exact mem_union_left _ (mem_range.mpr early)
    have appended:=append_tail hk (n-2*t) t
    rw [Nat.sub_add_cancel (show 2*t ≤ n by omega)] at appended
    obtain ⟨i,lo,hi,jump⟩:=intervening (f:=r k) (Nat.sub_le n (2*t)) (by omega)
    have iJ : i∈J := mem_filter.mpr ⟨mem_range.mpr (by omega),jump⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,iJ,mem_Ioc.mpr ⟨hi,by omega⟩⟩)
  have total:=(card_le_card cover).trans (card_union_le ..)
  have widths : (J.biUnion I).card ≤ J.card*(2*t) := by
    apply (card_biUnion_le (s:=J) (t:=I)).trans
    simp [I,Nat.card_Ioc]
  rw [card_range] at total
  have ct:=Nat.mul_le_mul_right (2*t) (count_rises k X)
  change J.card*(2*t) ≤ r k X*(2*t) at ct
  nlinarith only [total,widths,ct]

#print axioms count_short_gaps
end Erdos142Adjacent
