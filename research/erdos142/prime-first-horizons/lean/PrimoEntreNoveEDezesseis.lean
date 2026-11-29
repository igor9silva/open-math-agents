import CoeficientesEmIntervaloPrimo

namespace Erdos142ShortPrime
open Nat Finset
set_option maxHeartbeats 2000000

private theorem linear_le_pow {a : ℕ} (ha : 10≤a) : 27*(2*a+6)≤2^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

private theorem small_factors {t : ℕ} (large : 4^10≤t) :
    8*t*(16*t)^sqrt (16*t)≤2^(t/3) := by
  let a := Nat.log 4 t
  have nz : t≠0 := by omega
  have al : 10≤a := (Nat.le_log_iff_pow_le (by decide : 1 < 4) nz).mpr large
  have low : 4^a≤t := Nat.pow_log_le_self _ nz
  have hi : t < 4^(a+1) := Nat.lt_pow_succ_log_self (by decide) t
  have sq : 4^a=(2^a)*(2^a) := by rw [←mul_pow]; rfl
  have bound := linear_le_pow al
  have high : 16*t≤(2^(a+3))^2 := by
    rw [pow_succ] at hi
    rw [pow_add,pow_two]
    rw [sq] at hi
    norm_num
    nlinarith only [hi]
  have rootLimit : sqrt (16*t)≤2^(a+3) := by simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt high
  have base : 16*t≤2^(2*a+6) := by
    convert high using 1
    rw [←pow_mul]
    congr 1
    omega
  have cost : 3*((2*a+6)*(2^(a+3)+1))≤t := by
    have hp : 0 < (2:ℕ)^a := by positivity
    have affordable : 2^(a+3)+1≤9*(2^a) := by rw [pow_add]; omega
    calc
      _ ≤ 3*((2*a+6)*(9*2^a)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ affordable)
      _ = (27*(2*a+6))*2^a := by ring
      _ ≤ 2^a*2^a := Nat.mul_le_mul_right _ bound
      _ = 4^a := sq.symm
      _ ≤ t := low
  calc
    _ ≤ 2^(2*a+6)*(2^(2*a+6))^sqrt (16*t) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left base _)
    _ = (2^(2*a+6))^(sqrt (16*t)+1) := (pow_succ' _ _).symm
    _ = 2^((2*a+6)*(sqrt (16*t)+1)) := (pow_mul _ _ _).symm
    _ ≤ 2^(t/3) := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      have h := Nat.mul_le_mul_left (2*a+6) (show sqrt (16*t)+1≤2^(a+3)+1 by omega)
      omega

/-- An elementary fixed-ratio interval sufficient for the composite grid obstruction. -/
theorem prime_in_interval {t : ℕ} (large : 4^10≤t) : ∃ p : ℕ,p.Prime ∧ 9*t < p ∧ p≤16*t := by
  by_contra! absent
  have pos : 0 < t := by omega
  have high := no_prime_bound t pos absent
  have lo := Nat.four_pow_lt_mul_centralBinom (8*t) (by omega)
  have bound : 8*t*centralBinom (8*t)≤4^(8*t) := calc
    _ ≤ (8*t)*((16*t)^sqrt (16*t)*4^(16*t/3)*(9*t).choose t) := Nat.mul_le_mul_left _ high
    _ = (8*t*(16*t)^sqrt (16*t)) * (9*t).choose t * 4^(16*t/3) := by ring
    _ ≤ (2^(t/3)*32^t)*4^(16*t/3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (small_factors large) (small_choose t))
    _ = 2^(t/3+5*t+2*(16*t/3)) := by
      rw [show 32=(2:ℕ)^5 by decide,show 4=(2:ℕ)^2 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add]
    _ ≤ 2^(2*(8*t)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4^(8*t) := by rw [pow_mul]; rfl
  omega

#print axioms prime_in_interval
end Erdos142ShortPrime
