import DensidadeDosRepresentantes

/-! The label and the least representative of an individual prime.
The representative determines its entire group, and the group product
increases its member by a uniformly budgeted factor. -/
namespace Erdos142Adaptive
open Finset
set_option maxHeartbeats 2200000

noncomputable def cluster (p L k q : ℕ) :=
  let h:=q.log2
  let S:=shell p L h
  let K:=width L k h
  chunk S K (ordinal S q/K)

noncomputable def factorLabel (p L k q : ℕ) := ∏ r∈cluster p L k q,r
noncomputable def factorRep (p L k q : ℕ) :=
  representative (shell p L q.log2) (width L k q.log2) q

theorem shell_of_prime {p L q : ℕ} (prime : q.Prime) (small : q < p) (above : L/2048 < q) :
    q∈shell p L q.log2 := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,prime⟩,above,rfl⟩

theorem factor_representation {p L k q : ℕ} (hq : q∈shell p L q.log2) (room : q.log2 < L) :
    factorRep p L k q∈pool p L k ∧ factorRep p L k q ≤ q ∧
      factorLabel p L k (factorRep p L k q)=factorLabel p L k q := by
  let S:=shell p L q.log2
  let K:=width L k q.log2
  let r:=factorRep p L k q
  have rep:=representative_spec (K:=K) hq
  change r∈S ∧ ordinal S r/K=ordinal S q/K ∧ r ≤ q at rep
  have logeq:= (mem_filter.mp rep.1).2.2
  have inside : r∈leaders p L k q.log2 := mem_image_of_mem _ hq
  refine ⟨mem_biUnion.mpr ⟨q.log2,mem_range.mpr room,inside⟩,rep.2.2,?_⟩
  change (∏ t∈cluster p L k r,t)=∏ t∈cluster p L k q,t
  simp only [cluster,logeq]
  rw [rep.2.1]

theorem factor_stretch {p L k q : ℕ} (kp : 0 < k) (hq : q∈shell p L q.log2) :
    ∃ a,factorLabel p L k q=q*a ∧ a ≤ 2^((L/64)/k) := by
  let S:=shell p L q.log2
  let K:=width L k q.log2
  have wk : 1 ≤ K := le_max_left ..
  obtain ⟨a,eq,bd⟩:=chunk_product (K:=K) hq (by omega)
    (fun t ht => (shell_info ht).2.2.2.le)
  have extent : (q.log2+1)*(K-1) ≤ (L/64)/k :=
    (Nat.le_div_iff_mul_le kp).mpr (by rw [Nat.mul_comm];exact width_cost ..)
  exact ⟨a,eq,bd.trans (Nat.pow_le_pow_right (by decide) extent)⟩

theorem factor_unit {p : ℕ} (prime : p.Prime) (L k q : ℕ) :
    ¬p∣factorLabel p L k q := by
  intro dv
  obtain ⟨r,hr,pr⟩:=(prime.prime.dvd_finsetProd_iff (S:=cluster p L k q) id).mp dv
  have hq:= (mem_filter.mp (mem_filter.mp hr).1).1
  have cap:=Nat.mem_primesLE.mp hq
  have le:=Nat.le_of_dvd cap.2.pos pr
  have pp:=prime.pos
  omega

#print axioms factor_representation
#print axioms factor_stretch
#print axioms factor_unit
end Erdos142Adaptive
