import Mathlib

/-! A finite generating-function estimate for 555tery's adaptive prime
grouping. Exponent vectors explicitly permit repeated representatives.
No passage to an infinite Euler product is needed. -/
namespace Erdos142Adaptive
open Finset
set_option maxHeartbeats 2200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def vectors (k : ℕ) : Finset (ι → Fin (k+1)) :=
  univ.filter (fun e => ∑ i,(e i).val=k)

theorem geometric_box {w : ℝ} (pos : 0 ≤ w) (small : 4*w ≤ 1) (n : ℕ) :
    (∑ i : Fin n,(2*w)^i.val) ≤ Real.exp (4*w) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (2*w)^i)]
  have mult := geom_sum_mul_neg (2*w) n
  have non : 0 ≤ (2*w)^n := by positivity
  have quad := mul_nonneg pos (sub_nonneg.mpr small)
  have lt : 0 < 1-2*w := by linarith
  have lim : (∑ i∈range n,(2*w)^i) ≤ 1+4*w := by
    apply (le_of_mul_le_mul_right ?_ lt)
    nlinarith only [mult,non,quad]
  exact lim.trans (by simpa [add_comm] using Real.add_one_le_exp (4*w))

theorem exponential_mass (k : ℕ) (w : ι → ℝ) (pos : ∀ i,0 ≤ w i) (small : ∀ i,4*w i ≤ 1) :
    (2:ℝ)^k*(∑ e∈vectors (ι:=ι) k,∏ i,(w i)^(e i).val) ≤ Real.exp (4*∑ i,w i) := by
  classical
  rw [mul_sum]
  have scale (e : ι → Fin (k+1)) (he : e∈vectors k) :
      (2:ℝ)^k*(∏ i,(w i)^(e i).val)=∏ i,(2*w i)^(e i).val := by
    have size := (mem_filter.mp he).2
    simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,size]
  rw [sum_congr rfl scale]
  calc
    _ ≤ ∑ e : ι → Fin (k+1),∏ i,(2*w i)^(e i).val := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro e _ _;exact prod_nonneg (fun i _ => pow_nonneg (by linarith [pos i]) _)
    _ = ∏ i,∑ x : Fin (k+1),(2*w i)^x.val :=
      (Fintype.prod_sum (fun (i : ι) (x : Fin (k+1)) => (2*w i)^x.val)).symm
    _ ≤ ∏ i,Real.exp (4*w i) := by
      apply prod_le_prod
      · intro i _;exact sum_nonneg (fun x _ => pow_nonneg (by linarith [pos i]) _)
      · intro i _;exact geometric_box (pos i) (small i) _
    _ = _ := by rw [mul_sum,Real.exp_sum]

#print axioms exponential_mass
end Erdos142Adaptive
