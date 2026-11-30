import QuadradosDeIncidenciasAfins

/-! Affine invariance removes the first pair radius from the moment
table. All coefficients in the resulting test are exact integers. -/
namespace Erdos142Gram
open Finset Erdos142AffineMoments Erdos142AffinePatterns
open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 1900000

omit [Fintype K] in
theorem dilate_pair (s c r : K) : transform (pair s c) r 0=pair (r*s) (r*c) := by
  simp only [transform,pair,image_insert,image_singleton,add_zero,mul_sub,mul_add]

theorem scale_invariance (A : Finset K) (r s c : K) (nz : r≠0) :
    count A (pair r 0∪pair (r*s) (r*c))=count A (pair 1 0∪pair s c) := by
  have eq : transform (pair 1 0∪pair s c) r 0=pair r 0∪pair (r*s) (r*c) := by
    rw [show transform (pair 1 0∪pair s c) r 0=transform (pair 1 0) r 0∪transform (pair s c) r 0 by exact Finset.image_union ..,
      dilate_pair,dilate_pair,mul_one,mul_zero]
  simpa only [eq] using same_count A (pair 1 0∪pair s c) r 0 nz

theorem collapsed_square (A : Finset K) (v u : K→ℤ) (v0 : v 0=0) :
    0 ≤ ∑ q : K,∑ b : K,(∑ r : K,v r*v (r*q)*autocorr u (r*b))*count A (pair 1 0∪pair q b) := by
  let C:=autocorr u
  have pos:=pair_gram_nonnegative A univ v u
  have row (r : K) :
      (∑ s : K,(v r*v s)*(∑ d : K,C d*count A (pair r 0∪pair s d)))=
      ∑ q : K,∑ b : K,(v r*v (r*q)*C (r*b))*count A (pair 1 0∪pair q b) := by
    by_cases zero : r=0
    · simp [zero,v0]
    let f (s : K):=(v r*v s)*(∑ d : K,C d*count A (pair r 0∪pair s d))
    change ∑ s : K,f s=_
    rw [←Equiv.sum_comp (Equiv.mulLeft₀ r zero) f]
    apply sum_congr rfl;intro q _
    change (v r*v (r*q))*(∑ d : K,C d*count A (pair r 0∪pair (r*q) d))=_
    let g (d : K):=C d*count A (pair r 0∪pair (r*q) d)
    change (v r*v (r*q))*(∑ d : K,g d)=_
    rw [←Equiv.sum_comp (Equiv.mulLeft₀ r zero) g,Finset.mul_sum]
    apply sum_congr rfl;intro b _
    change (v r*v (r*q))*(C (r*b)*count A (pair r 0∪pair (r*q) (r*b)))=_
    rw [scale_invariance A r q b zero];ring
  change 0 ≤ ∑ r : K,∑ s : K,(v r*v s)*(∑ d : K,C d*count A (pair r 0∪pair s d)) at pos
  simp only [row] at pos
  refine pos.trans_eq ?_
  symm
  rw [sum_comm (f:=fun r q : K => ∑ b : K,(v r*v (r*q)*C (r*b))*count A (pair 1 0∪pair q b))]
  apply sum_congr rfl;intro q _
  rw [sum_comm (f:=fun r b : K => (v r*v (r*q)*C (r*b))*count A (pair 1 0∪pair q b))]
  simp only [sum_mul,C]

theorem gram_certificate {ι : Type*} (I : Finset ι) (A : Finset K) (v : ι→K→ℤ) (u : K→ℤ)
    (v0 : ∀ j∈I,v j 0=0) :
    0 ≤ ∑ q : K,∑ b : K,
      (∑ r : K,(∑ j∈I,v j r*v j (r*q))*autocorr u (r*b))*count A (pair 1 0∪pair q b) := by
  have pos:=sum_nonneg (s:=I) fun j hj => collapsed_square A (v j) u (v0 j hj)
  refine pos.trans_eq ?_
  symm
  rw [sum_comm (s:=I) (t:=(univ:Finset K))]
  apply sum_congr rfl;intro q _
  rw [sum_comm (s:=I) (t:=(univ:Finset K))]
  apply sum_congr rfl;intro b _
  simp only [←sum_mul]
  congr 1
  rw [sum_comm (s:=I) (t:=(univ:Finset K))]
  simp only [sum_mul]

theorem signed_bound {ι : Type*} (I : Finset ι) (z a : ι→ℤ) (M : ℤ)
    (range_ : ∀ i∈I,0 ≤ z i ∧ z i ≤ M) :
    (∑ i∈I,a i*z i) ≤ (∑ i∈I,max 0 (a i))*M := by
  rw [Finset.sum_mul]
  apply sum_le_sum;intro i hi
  obtain ⟨lower,upper⟩:=range_ i hi
  exact (mul_le_mul_of_nonneg_right (le_max_right ..) lower).trans
    (mul_le_mul_of_nonneg_left upper (le_max_left ..))

#print axioms gram_certificate
#print axioms signed_bound
end Erdos142Gram
