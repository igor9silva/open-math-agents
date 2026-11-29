import PrimosQueDetectamOCurvamento

/-! A finite prime-product test for affine singleton-row traces. The
criterion is the interface between the finite geometry and estimates for
primes in arithmetic progressions in 555tery's log 5. -/
namespace Erdos142Newton
open Finset Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2400000

def testingPrimes (m L : ℕ) := (Nat.primesLE L).filter (fun ell => m ∣ ell-1)
def testingProduct (m L : ℕ) := ∏ ell∈testingPrimes m L,ell

theorem prime_product_dvd {p N u L m : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0 < p) (fits : (u+L)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u L H col)
    (mm : 1 < m) (higher : ∀ k,m < k → k < L → coeff (fun i => (col i:ℤ)) k=0) :
    testingProduct m L ∣ (coeff (fun i => (col i:ℤ)) m).natAbs := by
  let a := (coeff (fun i => (col i:ℤ)) m).natAbs
  by_cases zero : a=0
  · change _ ∣ a;simp [zero]
  have sub : testingPrimes m L ⊆ a.primeFactors := by
    intro ell he
    obtain ⟨ep,div⟩ := mem_filter.mp he
    have prime := Nat.prime_of_mem_primesLE ep
    let : Fact ell.Prime := ⟨prime⟩
    have me := Nat.le_of_dvd (show 0 < ell-1 by have := prime.two_le;omega) div
    have witness := row_prime_dvd (ell:=ell) pp fits hit run mm (by omega) (Nat.mem_primesLE.mp ep).1 div higher
    exact Nat.mem_primeFactors.mpr ⟨prime,Int.ofNat_dvd_left.mp witness,zero⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd a)

theorem eliminate_highest {p N u L : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0 < p) (fits : (u+L)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u L H col)
    (obstruction : ∀ m,1 < m → m < L → m < degreeLimit p →
      coeff (fun i => (col i:ℤ)) m≠0 →
      (∀ k,m < k → k < L → coeff (fun i => (col i:ℤ)) k=0) → False) :
    ∀ k,1 < k → k < L → coeff (fun i => (col i:ℤ)) k=0 := by
  classical
  let f : ℕ → ℤ := fun i => col i
  let bad := (range L).filter (fun i => 1 < i ∧ coeff f i≠0)
  intro k kk kl
  by_contra nz
  have km : k∈bad := mem_filter.mpr ⟨mem_range.mpr kl,kk,nz⟩
  let m := bad.max' ⟨k,km⟩
  have mem : m∈bad := max'_mem .. 
  obtain ⟨ml,mm,non⟩ := mem_filter.mp mem
  have len := mem_range.mp ml
  have tr := run_trace pp fits hit run
  have pres : PreservesThrough f m := by
    intro a d dp upto
    have last_ : a+d < L := by omega
    have down := tr.decreasing a (a+d) (by omega) last_
    have dv := tr.divisible a d dp last_
    have int_ : (d:ℤ) ∣ (col a:ℤ)-col (a+d) := by exact_mod_cast dv
    simpa only [f,neg_sub] using dvd_neg.mpr int_
  have bound (v : ℕ) (vm : v ≤ m) : |f v| ≤ (p:ℤ) := by
    dsimp only [f];rw [abs_of_nonneg (Int.natCast_nonneg _)];exact_mod_cast (tr.bounded v (by omega)).2
  have short : m < degreeLimit p := by
    by_contra! bigger;exact non (high_coeff_zero pres bound bigger)
  have vanishes (i : ℕ) (above : m < i) (in_ : i < L) : coeff f i=0 := by
    by_contra ne;have mem' : i∈bad := mem_filter.mpr ⟨mem_range.mpr in_,by omega,ne⟩
    exact above.not_ge (le_max' _ _ mem')
  exact obstruction m mm len short non vanishes

theorem no_curvature {p N u L : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0 < p) (fits : (u+L)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u L H col)
    (test : ∀ m,1 < m → m < L → m < degreeLimit p → 2^m*p < testingProduct m L) :
    ∀ k,1 < k → k < L → coeff (fun i => (col i:ℤ)) k=0 := by
  apply eliminate_highest pp fits hit run
  intro m mm len short non vanishes
  have bound (v : ℕ) (vm : v ≤ m) : |(col v:ℤ)| ≤ (p:ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (run.columns v (by omega)).2
  have dv := prime_product_dvd pp fits hit run mm vanishes
  have cost := (Nat.le_of_dvd (Int.natAbs_pos.mpr non) dv).trans (coefficient_size bound)
  exact (test m mm len short).not_ge cost

theorem affine_of_vanishing {L : ℕ} {col : ℕ → ℕ}
    (vanish : ∀ k,1 < k → k < L → coeff (fun i => (col i:ℤ)) k=0)
    {x : ℕ} (xl : x < L) : (col x:ℤ)=col 0+(x:ℤ)*((col 1:ℤ)-col 0) := by
  let f : ℕ → ℤ := fun i => col i
  have eq : partialSum f 2 x=f x := by
    by_cases small : x<2
    · exact interpolation_below small
    · rw [←interpolation f x];unfold partialSum
      apply sum_subset_zero_on_sdiff (range_mono (by omega : 2 ≤ x+1)) ?_ (fun _ _ => rfl)
      intro i hi;obtain ⟨left,right⟩ := mem_sdiff.mp hi
      have ix := mem_range_succ_iff.mp left
      simp only [mem_range,not_lt] at right
      rw [show coeff f i=0 from vanish _ (by omega) (by omega),mul_zero]
  simpa [partialSum,coeff,sum_range_succ,fwdDiff,f] using eq.symm

theorem affine_by_primes {p N u L : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (pp : 0 < p) (fits : (u+L)*p ≤ N) (hit : hits p N H) (run : SingletonRun p u L H col)
    (test : ∀ m,1 < m → m < L → m < degreeLimit p → 2^m*p < testingProduct m L)
    {x : ℕ} (xl : x < L) : (col x:ℤ)=col 0+(x:ℤ)*((col 1:ℤ)-col 0) := by
  exact affine_of_vanishing (no_curvature pp fits hit run test) xl

#print axioms affine_by_primes
end Erdos142Newton
