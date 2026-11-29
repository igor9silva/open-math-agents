/-
The small-prime product estimate follows the formal Erdős proof in
Mathlib.NumberTheory.Bertrand by Patrick Stevens and Bolton Bailey (Apache 2.0).
The additional factor accounts for primes between 8t and 9t.
-/
import Mathlib.NumberTheory.Bertrand

namespace Erdos142ShortPrime
open Nat Finset
set_option maxHeartbeats 1900000

private theorem low_product (n : ℕ) (hn : 2 < n) :
    (∏ p ∈ (range (2*n/3+1)).filter Nat.Prime,p^(centralBinom n).factorization p)
      ≤ (2*n)^sqrt (2*n)*4^(2*n/3) := by
  let S := (range (2*n/3+1)).filter Nat.Prime
  let f := fun p => p^(centralBinom n).factorization p
  change (∏ p∈S, f p)≤_
  rw [←prod_filter_mul_prod_filter_not S (·≤sqrt (2*n))]
  apply Nat.mul_le_mul
  · have small : (S.filter (·≤sqrt (2*n))).card≤sqrt (2*n) := by
      calc
        _ ≤ (Icc 1 (sqrt (2*n)):Finset ℕ).card := card_le_card (fun p hp => by
          obtain ⟨hs,lim⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(mem_filter.mp hs).2.pos,lim⟩)
        _ = _ := by simp
    calc
      _ ≤ ∏ _p∈S.filter (·≤sqrt (2*n)),2*n := prod_le_prod' (fun _ _ => pow_factorization_choose_le (by omega))
      _ ≤ _ := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2*n) small
  · apply le_trans _ (primorial_le_four_pow (2*n/3))
    calc
      _ ≤ ∏ p∈S.filter (fun p => ¬p≤sqrt (2*n)),p := by
        apply prod_le_prod'
        intro p hp
        have prime : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
        have bound := Nat.factorization_choose_le_one (k:=n) (Nat.sqrt_lt'.mp (lt_of_not_ge (mem_filter.mp hp).2))
        exact (Nat.pow_le_pow_right prime.pos bound).trans (pow_one p).le
      _ ≤ ∏ p∈S,p := prod_le_prod_of_subset_of_one_le' (filter_subset _ _) (fun _ hp _ => (mem_filter.mp hp).2.pos)

theorem no_prime_bound (t : ℕ) (ht : 0 < t)
    (absent : ∀ p, p.Prime → 9*t < p → 16*t < p) :
    centralBinom (8*t) ≤ (16*t)^sqrt (16*t) * 4^(16*t/3) * (9*t).choose t := by
  let n := 8*t
  have nval : n=8*t := rfl
  have total : 2*n=16*t := by omega
  let L := (range (2*n/3+1)).filter Nat.Prime
  let U := (Ioc n (9*t)).filter Nat.Prime
  let f := fun p => p^(centralBinom n).factorization p
  have split : centralBinom n=(∏ p∈L,f p)*(∏ p∈U,f p) := by
    rw [←prod_union]
    · rw [←Nat.prod_pow_factorization_centralBinom n]
      symm
      apply prod_subset
      · intro p hp
        rcases mem_union.mp hp with l|u
        · have h := mem_range.mp (mem_filter.mp l).1
          exact mem_range.mpr (by omega)
        · have h := (mem_Ioc.mp (mem_filter.mp u).1).2
          exact mem_range.mpr (by omega)
      · intro p hp out
        have lim := mem_range.mp hp
        by_cases prime : p.Prime
        · have big : 2*n/3 < p := by
            by_contra! h
            exact out (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),prime⟩))
          by_cases small : p≤n
          · change p^(centralBinom n).factorization p=1
            rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) small (by omega),pow_zero]
          · have top : p≤9*t := by by_contra! huge; have := absent p prime huge; omega
            exact False.elim (out (mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,top⟩,prime⟩)))
        · change p^(centralBinom n).factorization p=1
          rw [factorization_eq_zero_of_not_prime _ prime,pow_zero]
    · apply disjoint_left.mpr
      intro p l u
      have one := mem_range.mp (mem_filter.mp l).1
      have two := (mem_Ioc.mp (mem_filter.mp u).1).1
      omega
  have extra : (∏ p∈U,f p)≤(9*t).choose t := by
    calc
      _ ≤ ∏ p∈U,p := by
        apply prod_le_prod'
        intro p hp
        have lo := (mem_Ioc.mp (mem_filter.mp hp).1).1
        have prime := (mem_filter.mp hp).2
        have square : 2*n < p^2 := by nlinarith [Nat.le_mul_self p, Nat.mul_le_mul_left p (show 2≤p by omega)]
        exact (Nat.pow_le_pow_right prime.pos (Nat.factorization_choose_le_one (k:=n) square)).trans (pow_one p).le
      _ ≤ _ := by
        apply le_of_dvd (choose_pos (by omega))
        apply prod_primes_dvd _ (fun p h => (mem_filter.mp h).2.prime)
        intro p h
        obtain ⟨hp,prime⟩ := mem_filter.mp h
        obtain ⟨lo,hi⟩ := mem_Ioc.mp hp
        exact prime.dvd_choose (by omega) (by omega) hi
  rw [←total,←nval,split]
  exact Nat.mul_le_mul (low_product n (by omega)) extra

theorem small_choose (t : ℕ) : (9*t).choose t≤32^t := by
  let F := fun i : ℕ => (1:ℕ)^i*8^(9*t-i)*(9*t).choose i
  have term := Finset.single_le_sum (f:=F) (fun i _ => Nat.zero_le (F i))
    (show t∈range (9*t+1) by apply mem_range.mpr; omega)
  have sum : ∑ i∈range (9*t+1),F i=9^(9*t) := (add_pow (1:ℕ) 8 (9*t)).symm
  rw [sum] at term
  change 1^t*8^(9*t-t)*(9*t).choose t≤9^(9*t) at term
  simp only [one_pow,one_mul,show 9*t-t=8*t by omega] at term
  have bound : 9^(9*t)≤8^(8*t)*32^t := calc
    _ = (9^9)^t := by rw [pow_mul]
    _ ≤ (8^8*32)^t := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow,pow_mul]
  exact Nat.le_of_mul_le_mul_left (term.trans bound) (by positivity)

#print axioms no_prime_bound
#print axioms small_choose
end Erdos142ShortPrime
