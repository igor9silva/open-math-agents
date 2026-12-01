import Mathlib

/-! Rotating a cyclic sequence at a least partial sum simultaneously meets the
global mean in every initial window. -/
namespace ParallelTriples.CyclicWindows
open Finset
set_option maxHeartbeats 0

/-- A cyclic sequence with nonnegative sum has a rotation with every prefix sum nonnegative. -/
theorem nonnegative_prefixes (n : ℕ) (pos : 0<n) (weight : ℕ → ℤ)
    (total : 0 ≤ ∑ j ∈ range n, weight j) :
    ∃ t < n, ∀ w ≤ n, 0 ≤ ∑ j ∈ range w, weight ((t+j)%n) := by
  let value := fun i : ℕ => ∑ j ∈ range i, weight (j%n)
  have periodic (i : ℕ) : value (n+i)=value n + value i := by
    simp [value,sum_range_add]
  have atN : 0 ≤ value n := by
    calc 0 ≤ ∑ j ∈ range n, weight j := total
         _ = value n := by
           apply sum_congr rfl
           intro j hj
           rw [Nat.mod_eq_of_lt (mem_range.mp hj)]
  obtain ⟨t,member,least⟩ := exists_min_image (range n) value ⟨0,mem_range.mpr pos⟩
  have ht := mem_range.mp member
  refine ⟨t,ht,?_⟩
  intro w hw
  have order : value t ≤ value (t+w) := by
    by_cases small : t+w<n
    · exact least _ (mem_range.mpr small)
    · let j := t+w-n
      have inside : j<n := by dsimp [j]; omega
      have eq : t+w=n+j := by dsimp [j]; omega
      have lb := least j (mem_range.mpr inside)
      rw [eq,periodic]
      omega
  have difference : value (t+w)=value t + ∑ j ∈ range w, weight ((t+j)%n) := by
    exact sum_range_add _ t w
  omega

/-- A single translate meets the ceiling of the global density times the length in every prefix. -/
theorem dense_prefixes (n k : ℕ) (pos : 0<n) (T : Finset ℕ) (bounded : T ⊆ range n)
    (many : k≤T.card) :
    ∃ t < n, ∀ w ≤ n, k*w ≤ n*((range w).filter (fun j => (t+j)%n ∈ T)).card := by
  let f := fun j : ℕ => (if j ∈ T then (n:ℤ) else 0) - (k:ℤ)
  have sum_shift (t w : ℕ) : (∑ j ∈ range w, f ((t+j)%n)) =
      (n:ℤ)*((range w).filter (fun j => (t+j)%n ∈ T)).card - (k:ℤ)*w := by
    simp only [f,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    rw [←sum_filter]
    simp [mul_comm]
  have complete : (range n).filter (fun j => j%n ∈ T) = T := by
    ext x
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨lt,h⟩
      simpa [Nat.mod_eq_of_lt lt] using h
    · intro hx
      have lt := mem_range.mp (bounded hx)
      exact ⟨lt,by simpa [Nat.mod_eq_of_lt lt] using hx⟩
  have base : (∑ j ∈ range n, f j) = ∑ j ∈ range n, f ((0+j)%n) := by
    apply sum_congr rfl
    intro x hx
    simp [Nat.mod_eq_of_lt (mem_range.mp hx)]
  have total : 0 ≤ ∑ j ∈ range n, f j := by
    rw [base,sum_shift]
    simp only [zero_add,complete]
    have bound : (k:ℤ)*n ≤ (T.card:ℤ)*n := by exact_mod_cast Nat.mul_le_mul_right n many
    linarith
  obtain ⟨t,ht,lower⟩ := nonnegative_prefixes n pos f total
  refine ⟨t,ht,?_⟩
  intro w hw
  have h := lower w hw
  rw [sum_shift] at h
  exact_mod_cast sub_nonneg.mp h

#print axioms dense_prefixes
end ParallelTriples.CyclicWindows
