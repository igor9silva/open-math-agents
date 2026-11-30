import Mathlib

/-! A signed certificate indexed by finitely many shapes may be checked by
a single integer evaluation. Bounds on each coefficient exclude carries,
including negative ones. -/
namespace Erdos142SignedLedger
open Finset
set_option maxHeartbeats 1200000

theorem digit_injective (B : ℤ) (pos : 0 < B) {n : ℕ} (c : Fin n → ℤ)
    (small : ∀ i, |c i| < B) (packed : (∑ i, c i * B ^ (i.val)) = 0) :
    ∀ i, c i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail := ∑ j : Fin n, c j.succ * B ^ j.val
    have step : c 0 + tail * B = 0 := by
      simpa [tail, Fin.sum_univ_succ, pow_succ, ←mul_assoc, sum_mul] using packed
    have h0 : c 0 = 0 := by
      have lt := abs_lt.mp (small 0)
      rcases lt_trichotomy tail 0 with neg | zero | plus
      · have h : tail ≤ -1 := by omega
        have mul := mul_le_mul_of_nonneg_right h pos.le
        linarith
      · simpa [zero] using step
      · have h : 1 ≤ tail := by omega
        have mul := mul_le_mul_of_nonneg_right h pos.le
        linarith
    have rest : tail = 0 := by
      rw [h0, zero_add] at step
      exact (mul_eq_zero.mp step).resolve_right (ne_of_gt pos)
    exact Fin.cases h0 (ih (fun j => c j.succ) (fun j => small j.succ) rest)

abbrev Term (n : ℕ) := Fin n × ℤ

def value {n : ℕ} (xs : List (Term n)) (z : Fin n → ℤ) :=
  (xs.map (fun t => t.2 * z t.1)).sum

def mass {n : ℕ} (xs : List (Term n)) := (xs.map (fun t => |t.2|)).sum

def weight {n : ℕ} (xs : List (Term n)) (i : Fin n) :=
  value xs (fun j => if i = j then 1 else 0)

theorem expand {n : ℕ} (xs : List (Term n)) (z : Fin n → ℤ) :
    value xs z = ∑ i, weight xs i * z i := by
  induction xs with
  | nil => simp [value,weight]
  | cons t ts ih =>
    simp only [value,List.map_cons,List.sum_cons] at ih ⊢
    simp only [weight,value,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
    rw [ih]
    congr 1
    simp [mul_ite,ite_mul]

theorem weight_small {n : ℕ} (xs : List (Term n)) (i : Fin n) : |weight xs i| ≤ mass xs := by
  induction xs with
  | nil => simp [weight,value,mass]
  | cons t ts ih =>
    change |t.2 * (if i=t.1 then 1 else 0) + weight ts i| ≤ |t.2| + mass ts
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    split_ifs <;> simp

theorem balance {n : ℕ} {B : ℤ} (xs : List (Term n)) (small : mass xs < B)
    (packed : value xs (fun i => B ^ i.val) = 0) (z : Fin n → ℤ) : value xs z = 0 := by
  have nonneg : 0 ≤ mass xs := List.sum_nonneg (fun v hv => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
    exact abs_nonneg _)
  have vanish := digit_injective B (lt_of_le_of_lt nonneg small) (weight xs)
    (fun i => (weight_small xs i).trans_lt small) ((expand xs _).symm.trans packed)
  rw [expand]
  simp [vanish]

theorem value_append {n : ℕ} (xs ys : List (Term n)) (z : Fin n → ℤ) :
    value (xs++ys) z = value xs z + value ys z := by simp [value]

theorem mass_append {n : ℕ} (xs ys : List (Term n)) :
    mass (xs++ys) = mass xs + mass ys := by simp [mass]

theorem value_rows {n k : ℕ} (rows : Fin k → List (Term n)) (z : Fin n → ℤ) :
    value (List.ofFn rows).flatten z = ∑ i, value (rows i) z := by
  induction k with
  | zero => simp [value]
  | succ k ih => rw [List.ofFn_succ, List.flatten_cons, value_append, ih, Fin.sum_univ_succ]

theorem mass_rows {n k : ℕ} (rows : Fin k → List (Term n)) :
    mass (List.ofFn rows).flatten = ∑ i, mass (rows i) := by
  induction k with
  | zero => simp [mass]
  | succ k ih => rw [List.ofFn_succ, List.flatten_cons, mass_append, ih, Fin.sum_univ_succ]

theorem value_row {n k : ℕ} (f : Fin k → Term n) (z : Fin n → ℤ) :
    value (List.ofFn f) z = ∑ i, (f i).2 * z (f i).1 := by
  simp [value,List.map_ofFn,List.sum_ofFn]

#print axioms balance
end Erdos142SignedLedger
