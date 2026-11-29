import PolinomioDeNewtonDoPrefixo

/-! A vanishing difference extrapolates one value from bounded previous
samples. The height bound is uniform in the length of the matched prefix. -/
namespace Erdos142Continuation
open Finset Erdos142Newton Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
open scoped fwdDiff
set_option maxHeartbeats 2400000

theorem extrapolate {g : ℕ → ℤ} {r k N : ℕ} (rk : r ≤ k)
    (diff : ((fwdDiff 1)^[r] g) (k-r)=0)
    (old : ∀ i,i < k → |g i| ≤ (N:ℤ)) : |g k| ≤ (2:ℤ)^r*N := by
  let x:=k-r
  let summand (i : ℕ) := (-1:ℤ)^(r-i)*(r.choose i:ℤ)*g (x+i)
  have at_end : x+r=k := by dsimp [x];omega
  have eq : (∑ i∈range (r+1),summand i)=0 := by
    rw [←diff]
    simpa [summand,x,zsmul_eq_mul,nsmul_eq_mul] using (fwdDiff_iter_eq_sum_shift (1:ℕ) g r (k-r)).symm
  rw [sum_range_succ,show summand r=g k by simp [summand,at_end]] at eq
  have cancel : g k= -(∑ i∈range r,summand i) := by omega
  have total : ∑ i∈range (r+1),(r.choose i:ℤ)=(2:ℤ)^r := by exact_mod_cast Nat.sum_range_choose r
  calc
    |g k|=|∑ i∈range r,summand i| := by rw [cancel,abs_neg]
    _ ≤ ∑ i∈range r,|summand i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i∈range r,(r.choose i:ℤ)*N := by
      apply sum_le_sum;intro i hi
      have fit : x+i < k := by have h:=mem_range.mp hi;omega
      simp only [summand,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (old _ fit) (Int.natCast_nonneg _)
    _ ≤ ∑ i∈range (r+1),(r.choose i:ℤ)*N := by
      rw [sum_range_succ];exact le_add_of_nonneg_right (by positivity)
    _ = _ := by rw [←sum_mul,total]

theorem extrapolated_distances {p N v k m : ℕ} {H : Finset ℕ} {A : ℕ → ℤ}
    (fit : H⊆Icc 1 N) (mk : m < k) (prev : matched p v k H (form A m)) :
    ∀ y∈available p v k H (form A m),(form A m k-y).natAbs ≤ 2^(m+2)*N := by
  have prior (i : ℕ) (ik : i < k) : |form A m i| ≤ (N:ℤ) := by
    obtain ⟨z,hz,eq⟩ := prev.2 i ik
    rw [eq,abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (mem_Icc.mp (fit (mem_inter.mp hz).1)).2
  have bound := extrapolate (r:=m+1) (by omega : m+1 ≤ k) (vanishing_difference A m _) prior
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_sdiff.mp hy).1
  have high : z ≤ N := (mem_Icc.mp (fit (mem_inter.mp hz).1)).2
  have absz : |(z:ℤ)| ≤ (N:ℤ) := by rw [abs_of_nonneg (Int.natCast_nonneg _)];exact_mod_cast high
  have ab := (abs_sub _ _).trans (add_le_add bound absz)
  have powpos : (1:ℤ) ≤ 2^(m+1) := one_le_pow₀ (by norm_num)
  have extra := mul_le_mul_of_nonneg_right powpos (Int.natCast_nonneg N)
  have result : |form A m k-(z:ℤ)| ≤ (2:ℤ)^(m+2)*N := by rw [pow_succ];nlinarith only [ab,extra]
  exact_mod_cast (show (((form A m k-(z:ℤ)).natAbs:ℕ):ℤ) ≤ (2:ℤ)^(m+2)*N by simpa only [Int.natCast_natAbs] using result)

theorem primorial_budget {s E k : ℕ} (large : 2^40 ≤ k) (scale : 2*(s*(1+E)) < k) :
    (2^s)^(1+E) < primorial k := by
  rw [←pow_mul]
  have lower := half_theta large
  have theta : Chebyshev.theta k=Real.log (primorial k) := by simp [Chebyshev.theta_eq_log_primorial]
  have pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have power : (2:ℝ)*(s*(1+E):ℕ) < k := by exact_mod_cast scale
  have cut : (s*(1+E):ℕ)*Real.log 2 < Real.log (primorial k) := by
    rw [←theta];nlinarith only [lower,mul_lt_mul_of_pos_right power pos]
  have logs : Real.log ((2:ℝ)^(s*(1+E))) < Real.log (primorial k) := by rw [Real.log_pow];exact cut
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by exact_mod_cast primorial_pos k)).mp logs

#print axioms extrapolated_distances
#print axioms primorial_budget
end Erdos142Continuation
