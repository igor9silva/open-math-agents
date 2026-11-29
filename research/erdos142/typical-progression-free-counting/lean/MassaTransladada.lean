import BlocosTransladados

/-! Uniform harmonic mass estimates on translated intervals of dyadic shells.
The lengths witnessing a decrease can lie anywhere inside their shell window. -/
namespace Erdos142LocalMass
open Finset Filter Real Erdos142Seven Erdos142ScaleLoss Erdos142ScaleBlocks
  Erdos142MovingBudget Erdos142TranslatedBlocks Erdos142DyadicMass
open scoped Topology BigOperators
set_option maxHeartbeats 1700000

noncomputable def band (P : ℕ → Prop) (a b : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Ico a b, if P n then 1/(n:ℝ) else 0

theorem band_nonneg (P : ℕ → Prop) (a b : ℕ) : 0 ≤ band P a b := by
  classical
  apply sum_nonneg
  intro n hn
  split_ifs <;> positivity

theorem local_dyadic (P : ℕ → Prop) (Q : ℕ → Prop) [DecidablePred Q]
    (S M : ℕ) (detect : ∀ i < M, Occupied P (S+i) → Q i) :
    band P (2^S) (2^(S+M)) ≤ (((range M).filter Q).card:ℝ) := by
  classical
  let f (n : ℕ) : ℝ := if P n then 1/(n:ℝ) else 0
  have shell (j : ℕ) : (∑ n ∈ Ico (2^j) (2^(j+1)), f n) ≤
      if Occupied P j then (1:ℝ) else 0 := by
    split_ifs with occ
    · calc
        _ ≤ ∑ _n ∈ Ico (2^j) (2^(j+1)), 1/(2:ℝ)^j := by
          apply sum_le_sum
          intro n hn
          have bound : (2:ℝ)^j ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
          dsimp only [f]
          split_ifs
          · exact one_div_le_one_div_of_le (by positivity) bound
          · positivity
        _ = 1 := by
          have size : (Ico (2^j) (2^(j+1)) : Finset ℕ).card=2^j := by
            rw [Nat.card_Ico,pow_succ]; omega
          rw [sum_const,size,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
          field_simp
    · apply le_of_eq (sum_eq_zero ?_)
      intro n hn
      exact if_neg (fun yes => occ ⟨n,(mem_Ico.mp hn).1,(mem_Ico.mp hn).2,yes⟩)
  have blocks (m : ℕ) (le : m ≤ M) : (∑ n ∈ Ico (2^S) (2^(S+m)), f n) ≤
      ∑ i ∈ range m, if Q i then (1:ℝ) else 0 := by
    induction m with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,←sum_Ico_consecutive f
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : S ≤ S+i))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : S+i ≤ S+(i+1)))]
      apply add_le_add (ih (by omega : i ≤ M))
      apply (shell (S+i)).trans
      by_cases occ : Occupied P (S+i)
      · simp [occ,detect i (by omega) occ]
      · simp [occ]; split_ifs <;> norm_num
  simpa only [band,f,←sum_filter,sum_const,nsmul_eq_mul,mul_one] using blocks M le_rfl

def backward (k W : ℕ) (c : ℝ) (n : ℕ) : Prop :=
  ∃ m : ℕ, 2^(Nat.log 2 n-W) ≤ m ∧ m ≤ n ∧ density k n ≤ c*density k m

private theorem hit {k S i W : ℕ} {c : ℝ} (yes : Occupied (backward k W c) (S+(i+W))) :
    Uneven k 2 (W+1) c (S+i) := by
  obtain ⟨n,low,high,m,mlo,mhi,drop⟩ := yes
  have level := Nat.log_eq_of_pow_le_of_lt_pow low high
  rw [level,show S+(i+W)-W=S+i by omega] at mlo
  have ncap : n ≤ 2^(S+i+(W+1)) := by simpa only [Nat.add_assoc] using high.le
  exact ⟨m,mem_Icc.mpr ⟨mlo,mhi.trans ncap⟩,n,mem_Icc.mpr ⟨mlo.trans mhi,ncap⟩,drop⟩

theorem local_budget {k t : ℕ} (hk : 3 ≤ k) (ht : 2^t < k) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (S M L W : ℕ) (c s : ℝ), 0 ≤ c → 0 ≤ s →
      (1+1/(2:ℝ)^L)^2*c ≤ exp (-s) →
      s*band (backward k W c) (2^S) (2^(S+M)) ≤
        s*(W+L:ℕ)+((L+L+(W+1):ℕ):ℝ)*(A+B*(M:ℝ)^(1/((t:ℝ)+1))) := by
  classical
  obtain ⟨A,B,pa,pb,all⟩ := any_start hk ht (by decide : 2 ≤ 2)
  refine ⟨A,B,pa,pb,?_⟩
  intro S M L W c s hc hs margin
  let P := backward k W c
  let Q (i : ℕ) := Occupied P (S+i)
  let R (i : ℕ) := Uneven k 2 (W+1) c (S+i)
  have shells := local_dyadic P Q S M (fun _ _ yes => yes)
  have shifted := shift_cover Q R M W (fun i _ yes => hit yes)
  have castCount : ((((range M).filter Q).card:ℝ)) ≤ W + ((caught k 2 (W+1) S M c).card:ℝ) := by
    exact_mod_cast shifted
  have multiplied := mul_le_mul_of_nonneg_left (shells.trans castCount) hs
  have windows := all S M L (W+1) c s hc hs margin
  dsimp only [P] at multiplied
  push_cast
  push_cast at windows
  nlinarith only [multiplied,windows]

#print axioms local_dyadic
#print axioms local_budget
end Erdos142LocalMass
