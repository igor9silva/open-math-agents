import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! The power-sum obstruction used in 555tery's affine trace argument,
over an arbitrary finite field. This is the classical elementary
divisor-of-q−1 consequence of Hermite's permutation polynomial criterion.
See https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263363927 -/
namespace Erdos142Diagonal
open Finset Polynomial
open scoped BigOperators
set_option maxHeartbeats 2000000

variable (K : Type*) [Field K] [Fintype K]

theorem sum_top_power : ∑ x : K, x^(Fintype.card K-1) = -1 := by
  classical
  let q := Fintype.card K
  have q1 : 1 < q := Fintype.one_lt_card
  have each (x : K) : x^(q-1)=(if x≠0 then (1:K) else 0) := by
    by_cases h : x=0
    · simp [h,show q-1≠0 by omega]
    · simpa [h,q] using FiniteField.pow_card_sub_one_eq_one x h
  change ∑ x : K, x^(q-1) = -1
  simp_rw [each]
  rw [←Finset.sum_filter]
  have dom : univ.filter (fun x : K => x ≠ 0)=univ.erase 0 := by ext x;simp
  rw [dom,Finset.sum_const,Finset.card_erase_of_mem (mem_univ (0:K)),Finset.card_univ]
  simp [Nat.cast_sub (show 1≤Fintype.card K by omega),FiniteField.cast_card_eq_zero K]

theorem sum_critical_degree (P : K[X]) (degree_ : P.natDegree=Fintype.card K-1) :
    ∑ x : K,P.eval x = -P.leadingCoeff := by
  classical
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [sum_comm,sum_range_succ]
  have lower : ∑ i∈range P.natDegree,∑ x : K,P.coeff i*x^i=0 := by
    apply sum_eq_zero;intro i hi
    rw [←mul_sum,FiniteField.sum_pow_lt_card_sub_one K i (by simpa [←degree_] using mem_range.mp hi),mul_zero]
  rw [lower,zero_add,←mul_sum,degree_,sum_top_power,←degree_,coeff_natDegree]
  simp

theorem degree_not_divisor (P : K[X]) (m2 : 1 < P.natDegree)
    (div : P.natDegree ∣ Fintype.card K-1) : ¬Function.Bijective (fun x : K => P.eval x) := by
  classical
  intro bij
  let q := Fintype.card K
  have q2 : 1 < q := Fintype.one_lt_card
  obtain ⟨s,degree_⟩ := div
  change q-1=P.natDegree*s at degree_
  have sp : 0<s := by by_contra! small;simp [show s=0 by omega] at degree_;omega
  have bigger := Nat.mul_le_mul_right s (show 2≤P.natDegree by omega)
  have lt : s<q-1 := by omega
  have pd : (P^s).natDegree=q-1 := by rw [natDegree_pow,degree_,Nat.mul_comm]
  have corner := sum_critical_degree K (P^s) pd
  simp only [eval_pow] at corner
  let e := Equiv.ofBijective (fun x => P.eval x) bij
  have perm : (∑ x : K,(P.eval x)^s)=∑ x : K,x^s := Equiv.sum_comp e (fun x : K => x^s)
  rw [perm,FiniteField.sum_pow_lt_card_sub_one K s lt] at corner
  have PN : P≠0 := fun eq => by simp [eq] at m2
  exact (leadingCoeff_ne_zero.mpr (pow_ne_zero s PN)) (by simpa using corner.symm)

#print axioms degree_not_divisor
end Erdos142Diagonal
