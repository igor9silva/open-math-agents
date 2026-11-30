import BlocosDeEscalas
import Mathlib.Algebra.BigOperators.Intervals

/-! Each occupied dyadic shell contributes at most one unit of harmonic
mass. The transfer applies to any predicate on positive integer lengths. -/
namespace Erdos142DyadicMass
open Finset Real Filter Erdos142ScaleBlocks Erdos142ScaleLoss Erdos142Seven
open scoped Topology BigOperators
set_option maxHeartbeats 1800000

noncomputable def mass (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Ico 1 N, if P n then 1/(n:ℝ) else 0

theorem mono (P : ℕ → Prop) {M N : ℕ} (h : M ≤ N) : mass P M ≤ mass P N := by
  classical
  apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right h)
  intro n _ _
  split_ifs <;> positivity

theorem dyadic (P Q : ℕ → Prop) [DecidablePred Q]
    (detect : ∀ j n : ℕ, 2^j ≤ n → n < 2^(j+1) → P n → Q j) (J : ℕ) :
    mass P (2^J) ≤ ((range J).filter Q).card := by
  classical
  let f (n : ℕ) : ℝ := if P n then 1/(n:ℝ) else 0
  have cap (j : ℕ) : (∑ n ∈ Ico (2^j) (2^(j+1)), f n) ≤ if Q j then 1 else 0 := by
    by_cases yes : Q j
    · rw [if_pos yes]
      have base : 0 < (2:ℝ)^j := by positivity
      calc
        _ ≤ ∑ _n ∈ Ico (2^j) (2^(j+1)), 1/(2:ℝ)^j := by
          apply sum_le_sum
          intro n hn
          have lower : (2:ℝ)^j ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
          dsimp only [f]
          split_ifs
          · exact one_div_le_one_div_of_le base lower
          · positivity
        _ = 1 := by
          have size : (Ico (2^j) (2^(j+1)) : Finset ℕ).card=2^j := by
            rw [Nat.card_Ico,pow_succ]; omega
          rw [sum_const,size,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
          field_simp
    · rw [if_neg yes]
      apply le_of_eq (sum_eq_zero ?_)
      intro n hn
      exact if_neg (fun mem => yes (detect j n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2 mem))
  have raw : (∑ n ∈ Ico 1 (2^J), f n) ≤ ∑ j ∈ range J, if Q j then (1:ℝ) else 0 := by
    induction J with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,←sum_Ico_consecutive f (show 1 ≤ 2^j by exact Nat.one_le_pow _ _ (by decide))
        (show 2^j ≤ 2^(j+1) by rw [pow_succ]; omega)]
      exact add_le_add ih (cap j)
  simpa only [mass,f,←sum_filter,sum_const,nsmul_eq_mul,mul_one] using raw

/-- A fixed multiplier p fits inside a fixed number of consecutive powers of two. -/
theorem dilation_detect {k p H : ℕ} {c : ℝ} (hp : 0 < p) (fits : 2*p ≤ 2^H)
    {j n : ℕ} (low : 2^j ≤ n) (high : n < 2^(j+1))
    (slow : (r k (p*n):ℝ) ≤ c*r k n) : Uneven k 2 H (c/p) j := by
  have pn : 0 < n := (show 0 < 2^j by positivity).trans_le low
  have upper : p*n ≤ 2^(j+H) := calc
    _ ≤ p*2^(j+1) := Nat.mul_le_mul_left _ high.le
    _ = 2^j*(2*p) := by rw [pow_succ]; ring
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ fits
  have before : n ≤ p*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ p by omega)
  refine ⟨n,mem_Icc.mpr ⟨low,before.trans upper⟩,p*n,mem_Icc.mpr ⟨low.trans before,upper⟩,?_⟩
  unfold density
  rw [Nat.cast_mul]
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have nn : 0 < (n:ℝ) := by exact_mod_cast pn
  rw [div_mul_div_comm,(div_le_div_iff_of_pos_right (mul_pos pp nn))]
  exact slow

#print axioms dyadic
#print axioms dilation_detect
end Erdos142DyadicMass
