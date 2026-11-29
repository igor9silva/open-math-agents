import InterpolacaoDeTracos
import MinimoMultiploExponencial
import LinhasDeUmaUnicaAusencia
import Mathlib.Data.Nat.Choose.Sum

/-! Every actual singleton-row trace is represented on its entire finite
domain by a Newton sum with logarithmically many terms. This formalizes
the interpolation step of 555tery's log 5 with explicit constants. -/
namespace Erdos142Newton
open Finset Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2400000

theorem coefficient_size {f : ℕ → ℤ} {k p : ℕ} (bound : ∀ i,i ≤ k → |f i| ≤ (p:ℤ)) :
    (coeff f k).natAbs ≤ 2^k*p := by
  have expansion : coeff f k=∑ i∈range (k+1),(-1:ℤ)^(k-i)*(k.choose i:ℤ)*f i := by
    simpa [coeff,zsmul_eq_mul,nsmul_eq_mul] using fwdDiff_iter_eq_sum_shift (1:ℕ) f k 0
  have total : ∑ i∈range (k+1),(k.choose i:ℤ)=(2:ℤ)^k := by exact_mod_cast Nat.sum_range_choose k
  have le : |coeff f k| ≤ (2:ℤ)^k*p := calc
    _ ≤ ∑ i∈range (k+1),|(-1:ℤ)^(k-i)*(k.choose i:ℤ)*f i| := by
      rw [expansion];apply Finset.abs_sum_le_sum_abs
    _ ≤ ∑ i∈range (k+1),(k.choose i:ℤ)*p := by
      apply sum_le_sum;intro i hi
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (bound _ (mem_range_succ_iff.mp hi)) (Int.natCast_nonneg _)
    _ = _ := by rw [←sum_mul,total]
  exact_mod_cast (show ((coeff f k).natAbs:ℤ) ≤ (2:ℤ)^k*p by simpa only [Int.natCast_natAbs] using le)

def degreeLimit (p : ℕ) := 10*(p.log2+65)

theorem high_coeff_zero {f : ℕ → ℤ} {p k : ℕ} (pres : PreservesThrough f k)
    (bound : ∀ i,i ≤ k → |f i| ≤ (p:ℤ)) (large : degreeLimit p ≤ k) : coeff f k=0 := by
  let h := k/10-5
  have big : p < 2^(p.log2+1) := Nat.lt_log2_self
  have rest := Nat.mod_add_div k 10
  have small := Nat.mod_lt k (by decide : 0<10)
  have fit : 10*(h+5) ≤ k := by dsimp [h,degreeLimit] at *;omega
  have gain : k+(p.log2+1) ≤ 11*h := by dsimp [h,degreeLimit] at *;omega
  have div : Nat.lcmUpto (10*(h+5)) ∣ Nat.lcmUpto k :=
    Finset.lcm_mono (fun _ hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans fit⟩)
  have high := (lcm_growth h).trans (Nat.le_of_dvd (Nat.lcmUpto_pos _) div)
  have low := coefficient_size bound
  have strict := Nat.mul_lt_mul_of_pos_left big (show 0 < (2:ℕ)^k by positivity)
  rw [←pow_add] at strict
  have boundPow : (2:ℕ)^(k+(p.log2+1)) ≤ 2^(11*h) := Nat.pow_le_pow_right (by decide) gain
  have divis := Int.ofNat_dvd_left.mp (lcm_coeff pres k le_rfl)
  by_contra nz
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) divis
  omega

theorem trace_interpolation {p L : ℕ} {col : ℕ → ℕ} (tr : Trace p L col) {x : ℕ}
    (xL : x<L) : (col x:ℤ)=partialSum (fun i => (col i:ℤ)) (degreeLimit p) x := by
  let f : ℕ → ℤ := fun i => col i
  change f x=partialSum f (degreeLimit p) x
  by_cases small : x<degreeLimit p
  · exact (interpolation_below small).symm
  rw [←interpolation f x];unfold partialSum
  symm
  apply sum_subset_zero_on_sdiff (range_mono (by omega : degreeLimit p ≤ x+1)) ?_ (fun _ _ => rfl)
  intro i hi
  obtain ⟨left,right⟩ := mem_sdiff.mp hi
  have ix : i ≤ x := mem_range_succ_iff.mp left
  have lim : degreeLimit p ≤ i := by simpa only [mem_range,not_lt] using right
  have pres : PreservesThrough f i := by
    intro a d dp upto
    have last_ : a+d<L := by omega
    have down := tr.decreasing a (a+d) (by omega) last_
    have dv := tr.divisible a d dp last_
    have dv' : (d:ℤ) ∣ (col a:ℤ)-col (a+d) := by exact_mod_cast (show d ∣ col a-col (a+d) from dv)
    simpa only [f,neg_sub] using dvd_neg.mpr dv'
  have bound (v : ℕ) (vi : v ≤ i) : |f v| ≤ (p:ℤ) := by
    dsimp only [f];rw [abs_of_nonneg (Int.natCast_nonneg _)];exact_mod_cast (tr.bounded v (by omega)).2
  rw [high_coeff_zero pres bound lim,mul_zero]

theorem singleton_interpolation {p N u L : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0<p) (fits : (u+L)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u L H col)
    {x : ℕ} (xL : x<L) : (col x:ℤ)=partialSum (fun i => (col i:ℤ)) (degreeLimit p) x :=
  trace_interpolation (run_trace pp fits hit run) xL

#print axioms high_coeff_zero
#print axioms singleton_interpolation
end Erdos142Newton
