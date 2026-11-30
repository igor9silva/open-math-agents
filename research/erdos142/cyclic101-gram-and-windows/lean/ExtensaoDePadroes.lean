import IncidenciasAfins
import DualAfim101

/-! Extension identities for affine pattern counts over a finite field.
Summing all one-point extensions of a template of size k multiplies its
incidence count by the number of target points still available. -/
namespace Erdos142AffinePatterns
open Finset Erdos142AffineMoments Erdos142AffineDual
open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 1200000

private theorem fiber_extensions (A S : Finset K) (u v : K) (nz : u≠0) :
    (∑ r∈univ \ S,incidence A (insert r S) (u,v))=
      ((A.card:ℤ)-S.card)*incidence A S (u,v) := by
  let e : K ≃ K := (Equiv.mulLeft₀ u nz).trans (Equiv.addRight v)
  let T := A.map e.symm.toEmbedding
  have memT (y : K) : y∈T ↔ u*y+v∈A := mem_map_equiv
  have sub (B : Finset K) : transform B u v⊆A ↔ B⊆T := by
    constructor
    · intro h x hx
      exact (memT x).mpr (h (mem_image.mpr ⟨x,hx,rfl⟩))
    · rintro h z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact (memT x).mp (h hx)
  by_cases present : S⊆T
  · have val (r : K) : incidence A (insert r S) (u,v)=(if r∈T then 1 else 0 : ℤ) := by
      simp [incidence,sub,insert_subset_iff,present]
    have matchFin : (univ \ S).filter (·∈T)=T \ S := by ext; simp [and_comm]
    have small : S.card≤T.card := card_le_card present
    simp only [val,←sum_filter,sum_const,nsmul_eq_mul,mul_one,matchFin,card_sdiff_of_subset present]
    rw [Nat.cast_sub small]
    simp [T,incidence,sub,present]
  · have val (r : K) : incidence A (insert r S) (u,v)=0 := by
      simp [incidence,sub,insert_subset_iff,present]
    simp only [val,sum_const_zero]
    simp [incidence,sub,present]

theorem extension (A S : Finset K) :
    (∑ r∈univ \ S,total (incidence A (insert r S)))=
      ((A.card:ℤ)-S.card)*total (incidence A S) := by
  rw [←total_scale]
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  exact fiber_extensions A S u v (mem_erase.mp hu).1

theorem pair_count (A : Finset K) (i j : K) (ne : i≠j) :
    total (incidence A {i,j})=(A.card:ℤ)*(A.card-1 : ℤ) := by
  have eq (p : K × K) : incidence A {i,j} p=load A {i} p*load A {j} p := by
    change _ = signs A p i*signs A p j
    rw [signs_eq,signs_eq]
    by_cases hi : p.1*i+p.2∈A <;> by_cases hj : p.1*j+p.2∈A <;>
      simp [incidence,transform,hi,hj,insert_subset_iff]
  have sep : Disjoint ({i}:Finset K) {j} := by simpa using ne
  simpa only [funext eq,mixed A _ _ sep,card_singleton,Nat.cast_one,one_mul]

/-- Fixed source points 0 and 1 parametrize all ordered, distinct triples. -/
theorem triple_count (A : Finset K) :
    (∑ r∈univ \ ({0,1}:Finset K),total (incidence A (insert r {0,1})))=
      (A.card:ℤ)*(A.card-1 : ℤ)*(A.card-2 : ℤ) := by
  rw [extension,pair_count A 0 1 zero_ne_one]
  simp only [card_insert_of_notMem (by simp : (0:K)∉({1}:Finset K)),card_singleton,Nat.cast_add,Nat.cast_one]
  ring

#print axioms extension
#print axioms triple_count
end Erdos142AffinePatterns
