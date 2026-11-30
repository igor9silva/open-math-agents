import JanelasEntreComprimentos

/-! Weighted counting. An exceptional endpoint must absorb almost the
whole free tail through increases in the shorter extremal function. -/
namespace Erdos142Adjacent
open Finset Erdos142Seven Erdos142MixedPlateau
set_option maxHeartbeats 2400000

private theorem telescope (k B X : ℕ) :
    (∑ x ∈ range X, (r k (B+x+1)-r k (B+x))) + r k B = r k (B+X) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_range_succ,show B+(X+1)=B+X+1 by omega]
    have mono : r k (B+X) ≤ r k (B+X+1) := ProgressionProduct.maxCard_monotone k (Nat.le_succ _)
    omega

/-- Summing length-h increments over a window costs h times r_k(X),
independently of the window's initial position. -/
theorem sum_increments (k B X h : ℕ) :
    (∑ x ∈ range X, (r k (B+x+h)-r k (B+x))) ≤ h*r k X := by
  induction h with
  | zero => simp
  | succ h ih =>
    have split (x : ℕ) : r k (B+x+(h+1))-r k (B+x) =
        (r k (B+x+h)-r k (B+x)) + (r k (B+h+x+1)-r k (B+h+x)) := by
      rw [show B+h+x=B+x+h by omega,show B+x+(h+1)=B+x+h+1 by omega]
      have h₁ : r k (B+x) ≤ r k (B+x+h) := ProgressionProduct.maxCard_monotone k (Nat.le_add_right ..)
      have h₂ : r k (B+x+h) ≤ r k (B+x+h+1) := ProgressionProduct.maxCard_monotone k (Nat.le_succ _)
      omega
    simp_rw [split]
    rw [sum_add_distrib,Nat.succ_mul]
    apply Nat.add_le_add ih
    have tel:=telescope k (B+h) X
    have cap : r k (B+h+X) ≤ r k (B+h)+r k X := ProgressionProduct.maxCard_add_le k (B+h) X
    omega

/-- Past the first 2t positions, every short gap pays b units of a
length-2t increment, provided that the appended tail has size at least m+b. -/
theorem weighted_after {k m b t : ℕ} (hk : 1 < k) (tail : m+b ≤ r (k+1) t) (B X : ℕ) :
    (gapWindow k m (B+2*t) X).card*b ≤ 2*t*r k X := by
  classical
  let S:=gapWindow k m (B+2*t) X
  let inc (x : ℕ):=r k (B+x+2*t)-r k (B+x)
  have charge (x : ℕ) (hx : x∈S) : b ≤ inc x := by
    obtain ⟨_,bad⟩:=mem_filter.mp hx
    have appended:=append_tail hk (B+x) t
    rw [show B+2*t+x=B+x+2*t by omega] at bad
    dsimp only [inc];omega
  have onS : S.card*b ≤ ∑ x ∈ S, inc x := by
    simpa using (sum_le_sum charge : (∑ _x ∈ S,b) ≤ ∑ x ∈ S,inc x)
  have sub : S ⊆ range X := filter_subset _ _
  have extend := sum_le_sum_of_subset_of_nonneg sub (f:=inc) (fun _ _ _ => Nat.zero_le _)
  exact (onS.trans extend).trans (sum_increments k B X (2*t))

private theorem discard_prefix {P : ℕ → Prop} [DecidablePred P] (h B X : ℕ) :
    ((range X).filter (fun x => P (B+x))).card ≤
      h + ((range X).filter (fun x => P (B+h+x))).card := by
  let T:=(range X).filter (fun x => P (B+h+x))
  have cover : (range X).filter (fun x => P (B+x)) ⊆ range h ∪ T.image (h+·) := by
    intro x hx
    obtain ⟨domain,yes⟩:=mem_filter.mp hx
    by_cases early : x<h
    · exact mem_union_left _ (mem_range.mpr early)
    · have back : B+h+(x-h)=B+x := by omega
      exact mem_union_right _ (mem_image.mpr ⟨x-h,mem_filter.mpr
        ⟨mem_range.mpr ((Nat.sub_le x h).trans_lt (mem_range.mp domain)),back.symm ▸ yes⟩,by omega⟩)
  have h₁ := (card_le_card cover).trans (card_union_le ..)
  rw [card_range] at h₁
  exact h₁.trans (Nat.add_le_add_left card_image_le h)

theorem weighted_gap_window {k m b t : ℕ} (hk : 1 < k) (tail : m+b ≤ r (k+1) t) (B X : ℕ) :
    (gapWindow k m B X).card*b ≤ 2*t*(b+r k X) := by
  classical
  have drop : (gapWindow k m B X).card ≤ 2*t+(gapWindow k m (B+2*t) X).card :=
    discard_prefix (P:=fun n => r (k+1) n < r k n+m) (2*t) B X
  have pay:=weighted_after hk tail B X
  calc
    _ ≤ (2*t+(gapWindow k m (B+2*t) X).card)*b := Nat.mul_le_mul_right b drop
    _ = 2*t*b+(gapWindow k m (B+2*t) X).card*b := Nat.add_mul ..
    _ ≤ 2*t*b+2*t*r k X := Nat.add_le_add_left pay _
    _ = _ := (Nat.mul_add ..).symm

theorem weighted_mixed_window {k m b t : ℕ} (hk : 1 < k) (tail : m+b ≤ r (k+1) t) (B a X : ℕ) :
    (mixedWindow k a m B X).card*b ≤ 2*t*(b+r k (w₂ k X)) :=
  (Nat.mul_le_mul_right b (mixed_le_gap hk B a X)).trans (weighted_gap_window hk tail _ _)

#print axioms weighted_gap_window
#print axioms weighted_mixed_window
end Erdos142Adjacent
