import ExtensaoDePadroes

/-! Affine pattern counts satisfy integer Gram inequalities. A periodic
weight on translates of a two-point pattern produces a nonnegative
quadratic form on pair shapes. These statements have no numerical
semidefinite-programming assumptions. -/
namespace Erdos142Gram
open Finset Erdos142AffineMoments Erdos142AffinePatterns
open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 1600000

abbrev count (A S : Finset K) := total (incidence A S)

theorem sum_total {ι : Type*} (s : Finset ι) (f : ι→K×K→ℤ) :
    total (fun g => ∑ i∈s,f i g)=∑ i∈s,total (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [total]
  | insert a s h ih => simp only [sum_insert h,total_add,ih]

omit [Fintype K] in
theorem incidence_product (A S T : Finset K) (g : K×K) :
    incidence A S g*incidence A T g=incidence A (S∪T) g := by
  classical
  have join : transform (S∪T) g.1 g.2=transform S g.1 g.2∪transform T g.1 g.2 := Finset.image_union ..
  by_cases hs : transform S g.1 g.2⊆A <;> by_cases ht : transform T g.1 g.2⊆A <;>
    simp [incidence,join,union_subset_iff,hs,ht]

theorem gram_nonnegative {ι : Type*} (s : Finset ι) (P : ι→Finset K) (v : ι→ℤ) (A : Finset K) :
    0 ≤ ∑ i∈s, ∑ j∈s, (v i*v j)*count A (P i∪P j) := by
  let f (g : K×K):=∑ i∈s,v i*incidence A (P i) g
  have pos : 0 ≤ total (fun g => f g ^ 2) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have expand (g : K×K) : f g ^ 2=∑ i∈s,∑ j∈s,(v i*v j)*incidence A (P i∪P j) g := by
    simp only [f,pow_two,sum_mul,mul_sum]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [←incidence_product];ring
  simpa only [funext expand,sum_total,total_scale] using pos

def pair (r i : K) : Finset K := {i-r,i+r}

omit [Fintype K] in
theorem translate_pair (r a b : K) : transform (pair r a) 1 b=pair r (a+b) := by
  simp only [transform,pair,image_insert,image_singleton,one_mul]
  rw [show a-r+b=a+b-r by ring,show a+r+b=a+b+r by ring]

theorem center_pair (A : Finset K) (r s i j : K) :
    count A (pair r i∪pair s j)=count A (pair r 0∪pair s (j-i)) := by
  have image : transform (pair r 0∪pair s (j-i)) 1 i=pair r i∪pair s j := by
    rw [show transform (pair r 0∪pair s (j-i)) 1 i=transform (pair r 0) 1 i∪transform (pair s (j-i)) 1 i by simp [transform],
      translate_pair,translate_pair,zero_add,sub_add_cancel]
  simpa only [image] using same_count A (pair r 0∪pair s (j-i)) 1 i one_ne_zero

def autocorr (u : K→ℤ) (c : K) := ∑ i : K,u i*u (i+c)

omit [DecidableEq K] in
theorem rearrange_corr (u : K→ℤ) (F : K→ℤ) :
    (∑ i : K,∑ j : K,u i*u j*F (j-i))=∑ c : K,autocorr u c*F c := by
  have inner (i : K) : (∑ j : K,u i*u j*F (j-i))=∑ c : K,u i*u (i+c)*F c := by
    have shifted:=Equiv.sum_comp (Equiv.addLeft i) (fun j : K => u i*u j*F (j-i))
    simpa only [Equiv.coe_addLeft,add_sub_cancel_left] using shifted.symm
  rw [sum_congr rfl (fun i _ => inner i),sum_comm]
  simp only [autocorr,sum_mul]

/-- A positive semidefinite block for every integer autocorrelation
kernel. Valid for every finite field without computing a Fourier character. -/
theorem pair_gram_nonnegative (A : Finset K) (R : Finset K) (v u : K→ℤ) :
    0 ≤ ∑ r∈R,∑ s∈R, (v r*v s)*(∑ c : K,autocorr u c*count A (pair r 0∪pair s c)) := by
  have main:=gram_nonnegative (R×ˢ (univ:Finset K)) (fun q : K×K => pair q.1 q.2)
    (fun q : K×K => v q.1*u q.2) A
  simp only [sum_product] at main
  convert main using 1
  apply sum_congr rfl;intro r _
  rw [sum_comm (s:=(univ:Finset K)) (t:=R)]
  apply sum_congr rfl;intro s _
  rw [←rearrange_corr u,Finset.mul_sum]
  apply sum_congr rfl;intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl;intro j _
  rw [center_pair A r s i j];ring

#print axioms pair_gram_nonnegative
end Erdos142Gram
