import FatorTendeAUm

/-! An elementary bound for the density of integers coprime to a factorial. -/
namespace Erdos142FactorialSieve
open Finset Filter
set_option maxHeartbeats 1800000

noncomputable def harmonicSum (Q : ℕ) : ℝ := ∑ d ∈ Icc 1 Q,(1:ℝ)/d

private theorem excess_multiple {d t : ℕ} (ht : 0<t) :
    (d*t).totient≤t.totient*(d+1) := by
  rw [Nat.totient_eq_card_coprime (d*t)]
  have sub : (range (d*t)).filter (fun x => (d*t).Coprime x) ⊆
      (range (d*t)).filter (fun x => t.Coprime x) := by
    intro x h
    obtain ⟨loc,cop⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨loc,cop.coprime_dvd_left (dvd_mul_left t d)⟩
  apply (card_le_card sub).trans
  simpa [Nat.mul_div_cancel _ ht] using Nat.Ico_filter_coprime_le (a:=t) 0 (d*t) ht.ne'

private theorem factor_contribution {F d : ℕ} (pos : 0<F) (hd : 0<d) (div : d∣F) :
    (F.totient:ℝ)/d ≤ 2*((F/d).totient:ℝ) := by
  obtain ⟨t,rfl⟩ := div
  have ht : 0<t := by
    by_contra! bad
    have z : t=0 := by omega
    simp [z] at pos
  have excess := excess_multiple (d:=d) ht
  have bound : (d*t).totient≤2*t.totient*d := by nlinarith [Nat.mul_le_mul_right t.totient hd]
  rw [Nat.mul_div_cancel_left _ hd]
  exact (div_le_iff₀ (by positivity : (0:ℝ)<d)).mpr (by exact_mod_cast bound)

theorem harmonic_sieve (Q : ℕ) :
    (Q.factorial.totient:ℝ)*harmonicSum Q ≤ 2*(Q.factorial:ℝ) := by
  let F := Q.factorial
  have fp : 0<F := Q.factorial_pos
  have inside : Icc 1 Q ⊆ F.divisors := by
    intro d h
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Icc.mp h).1 (mem_Icc.mp h).2,fp.ne'⟩
  have total : ∑ d ∈ Icc 1 Q,(F/d).totient ≤ F := calc
    _ ≤ ∑ d ∈ F.divisors,(F/d).totient := sum_le_sum_of_subset_of_nonneg inside (by intros; omega)
    _ = F := by rw [Nat.sum_div_divisors,Nat.sum_totient]
  change (F.totient:ℝ)*harmonicSum Q ≤ 2*(F:ℝ)
  calc
    _ = ∑ d ∈ Icc 1 Q,(F.totient:ℝ)/d := by simp [harmonicSum,mul_sum,div_eq_mul_inv]
    _ ≤ ∑ d ∈ Icc 1 Q,2*((F/d).totient:ℝ) := by
      apply sum_le_sum
      intro d h
      exact factor_contribution fp (mem_Icc.mp h).1 (Nat.dvd_of_mem_divisors (inside h))
    _ = 2*((∑ d ∈ Icc 1 Q,(F/d).totient:ℕ):ℝ) := by push_cast; rw [mul_sum]
    _ ≤ 2*(F:ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 total

theorem harmonic_unbounded : Tendsto harmonicSum atTop atTop := by
  convert Real.tendsto_sum_range_one_div_nat_succ_atTop using 1
  funext n
  unfold harmonicSum
  rw [show Icc 1 n=Ico 1 (n+1) by ext d; simp,sum_Ico_eq_sum_range]
  simp [add_comm]

theorem small_fraction {δ : ℝ} (hδ : 0<δ) :
    ∃ Q : ℕ,3≤Q ∧ (Q.factorial.totient:ℝ)/(Q.factorial:ℝ)<δ := by
  obtain ⟨Q,above,large⟩ := ((eventually_ge_atTop (3:ℕ)).and
    (harmonic_unbounded.eventually_gt_atTop (2/δ))).exists
  refine ⟨Q,above,?_⟩
  have Fp : 0<(Q.factorial:ℝ) := by exact_mod_cast Q.factorial_pos
  have hpos : 0<harmonicSum Q := (div_pos (by norm_num) hδ).trans large
  have expense := (div_lt_iff₀ hδ).mp large
  have sieve := harmonic_sieve Q
  apply (div_lt_iff₀ Fp).mpr
  by_contra! bad
  have one := mul_le_mul_of_nonneg_right bad hpos.le
  have two := mul_lt_mul_of_pos_right expense Fp
  nlinarith only [one,two,sieve]

#print axioms small_fraction
end Erdos142FactorialSieve
