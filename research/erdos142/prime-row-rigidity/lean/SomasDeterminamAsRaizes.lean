import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.FieldTheory.Finite.Basic

/-! In characteristic ell, a multiset of fewer than ell entries is
determined by its cardinality and that many power sums. This is the
Newton-identity step of the Wan–Shiue–Chen value-set bound. -/
namespace Erdos142ValueSets
open Finset
set_option maxHeartbeats 2600000

variable {ell : ℕ} [Fact ell.Prime]
local notation "K" => ZMod ell

noncomputable def elementary {ι : Type*} [Fintype ι] (a : ι → K) (k : ℕ) : K :=
  ((univ : Finset ι).val.map a).esymm k

theorem recurrence {ι : Type*} [Fintype ι] (a : ι → K) (k : ℕ) :
    (k:K)*elementary a k=(-1)^(k+1)*
      ∑ t∈(antidiagonal k).filter (fun t => t.1 < k),(-1)^t.1*elementary a t.1*∑ i,(a i)^t.2 := by
  classical
  have h := congrArg (MvPolynomial.aeval a : MvPolynomial ι K → K) (MvPolynomial.mul_esymm_eq_sum ι K k)
  simpa only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,MvPolynomial.aeval_esymm_eq_multiset_esymm,
    MvPolynomial.psum,MvPolynomial.aeval_X,elementary] using h

theorem equal_elementary {ι τ : Type*} [Fintype ι] [Fintype τ] (a : ι → K) (b : τ → K)
    {D : ℕ} (small : D < ell) (sums : ∀ t,1 ≤ t → t ≤ D → (∑ i,(a i)^t)=∑ i,(b i)^t) :
    ∀ k,k ≤ D → elementary a k=elementary b k := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro kd
    by_cases z : k=0
    · subst k;unfold elementary
      rw [←MvPolynomial.aeval_esymm_eq_multiset_esymm ι K 0 a,
        ←MvPolynomial.aeval_esymm_eq_multiset_esymm τ K 0 b]
      simp
    have kn : (k:K)≠0 := by
      intro zero
      have dvd := (ZMod.natCast_eq_zero_iff ..).mp zero
      have big := Nat.le_of_dvd (by omega : 0 < k) dvd
      omega
    apply mul_left_cancel₀ kn
    rw [recurrence,recurrence]
    congr 1;apply sum_congr rfl
    intro t ht
    obtain ⟨where_,low⟩ := mem_filter.mp ht
    have eq := mem_antidiagonal.mp where_
    rw [ih t.1 low (by omega),sums t.2 (by omega) (by omega)]

theorem same_roots_of_power_sums {ι τ : Type*} [Fintype ι] [Fintype τ] (a : ι → K) (b : τ → K)
    {D : ℕ} (ca : Fintype.card ι=D) (cb : Fintype.card τ=D) (small : D < ell)
    (sums : ∀ t,1 ≤ t → t ≤ D → (∑ i,(a i)^t)=∑ i,(b i)^t) :
    ∀ i,∃ j,a i=b j := by
  classical
  let A:=(univ : Finset ι).val.map a
  let B:=(univ : Finset τ).val.map b
  have cs : A.card=D := by simp [A,ca]
  have ds : B.card=D := by simp [B,cb]
  have symm_ (k : ℕ) (kd : k ≤ D) : A.esymm k=B.esymm k := equal_elementary a b small sums k kd
  have pol : (A.map (fun t => Polynomial.X-Polynomial.C t)).prod=
      (B.map (fun t => Polynomial.X-Polynomial.C t)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm,cs,ds]
    apply sum_congr rfl
    intro k hk;rw [symm_ k (mem_range_succ_iff.mp hk)]
  intro i
  have evaluated := congrArg (Polynomial.eval (a i)) pol
  simp only [A,B,Multiset.map_map] at evaluated
  change Polynomial.eval (a i) (∏ j:ι,(Polynomial.X-Polynomial.C (a j)))=
    Polynomial.eval (a i) (∏ j:τ,(Polynomial.X-Polynomial.C (b j))) at evaluated
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at evaluated
  have zero : (∏ j:ι,(a i-a j))=0 := prod_eq_zero (mem_univ i) (sub_self _)
  rw [zero] at evaluated
  obtain ⟨j,_,val⟩ := prod_eq_zero_iff.mp evaluated.symm
  exact ⟨j,sub_eq_zero.mp val⟩

#print axioms same_roots_of_power_sums
end Erdos142ValueSets
