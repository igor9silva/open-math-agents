import DiferencasDePassoGrande
import CertificadoDeAfinidade
import ComprimentoDaJanelaDiagonal

/-! Odd primes detect degree two. For higher degrees a large-step
difference can replace any information about primes in progressions. -/
namespace Erdos142Newton
open Finset Erdos142PrimeRigidity Erdos142MissingSites Erdos142Diagonal
set_option maxHeartbeats 2350000

theorem quadratic_product {T : ℕ} (two : 2 ≤ T) : primorial T=2*testingProduct 2 T := by
  have eq : testingPrimes 2 T=(Nat.primesLE T).erase 2 := by
    ext ell
    simp only [testingPrimes,mem_filter,mem_erase]
    constructor
    · rintro ⟨prime,even⟩
      refine ⟨?_,prime⟩
      rintro rfl;norm_num at even
    · rintro ⟨ne,prime⟩
      exact ⟨prime,even_iff_two_dvd.mp ((Nat.prime_of_mem_primesLE prime).even_sub_one ne)⟩
  have mem : 2∈Nat.primesLE T := Nat.mem_primesLE.mpr ⟨two,Nat.prime_two⟩
  rw [primorial_eq_prod_primesLE,testingProduct,eq]
  exact (mul_prod_erase (Nat.primesLE T) id mem).symm

theorem quadratic_test {p T : ℕ} (pp : 0 < p) (big : 2^40 ≤ T) (scale : 2*(bits p+4) ≤ T) :
    2^2*p < testingProduct 2 T := by
  have lower := half_theta big
  have lb := log_by_bits p
  have pos : (0:ℝ) < p := by exact_mod_cast pp
  have lp := (Real.log_le_log pos (show (p:ℝ) ≤ (p:ℝ)+1 by linarith)).trans lb
  have large : 2*((bits p:ℝ)+4) ≤ (T:ℝ) := by exact_mod_cast scale
  have ln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ln8 : Real.log (8:ℝ)=3*Real.log 2 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow];norm_num
  have theta : Chebyshev.theta T=Real.log (primorial T) := by simp [Chebyshev.theta_eq_log_primorial]
  have logGT : Real.log ((8:ℝ)*p) < Real.log (primorial T) := by
    rw [←theta,Real.log_mul (by norm_num : (8:ℝ)≠0) pos.ne',ln8]
    nlinarith only [lower,lp,mul_le_mul_of_nonneg_right large ln2.le,ln2]
  have val := (Real.log_lt_log_iff (by positivity) (by exact_mod_cast primorial_pos T)).mp logGT
  have nv : 8*p < primorial T := by exact_mod_cast val
  rw [quadratic_product (by omega)] at nv;omega

theorem affine_by_two_tests {p N u L : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0 < p) (fits : (u+L)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u L H col)
    (test : ∀ m,1 < m → m < L → m < degreeLimit p →
      2^m*p < testingProduct m L ∨ ∃ h,0 < h ∧ m*h < L ∧ 2^m*p < h^m)
    {x : ℕ} (xl : x < L) : (col x:ℤ)=col 0+(x:ℤ)*((col 1:ℤ)-col 0) := by
  apply affine_of_vanishing (L:=L) _ xl
  apply eliminate_highest pp fits hit run
  intro m mm mL short nz higher
  have bound (i : ℕ) (hi : i < L) : |(col i:ℤ)| ≤ (p:ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (run.columns i hi).2
  rcases test m mm mL short with primeTest|⟨h,positive,room,power⟩
  · have dv := prime_product_dvd pp fits hit run mm higher
    have cost := (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dv).trans (coefficient_size (fun i hi => bound i (by omega)))
    exact primeTest.not_ge cost
  · have size := large_step_bound positive room higher bound
    have one := Int.natAbs_pos.mpr nz
    exact power.not_ge ((Nat.le_mul_of_pos_right (h^m) one).trans size)

#print axioms quadratic_test
#print axioms affine_by_two_tests
end Erdos142Newton
