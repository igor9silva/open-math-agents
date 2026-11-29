import CompacidadeDosPrefixos

namespace Erdos142PrefixCompactness
open Finset Erdos142Seven Erdos142TernaryAssembly
open scoped Topology
set_option maxHeartbeats 1300000

def attainable (k : ℕ) : Set ℝ := {c | ∃ A : Set ℕ,A.Infinite ∧ A.IsAPOfLengthFree k ∧
  ∀ n,(r k n:ℝ) ≤ c*count A n}

def finiteFactors (k H : ℕ) : Set ℝ := {c | ∃ S : Finset ℕ,S⊆Icc 1 H ∧
  (S:Set ℕ).IsAPOfLengthFree k ∧ ∀ n≤H,(r k n:ℝ) ≤ c*count (S:Set ℕ) n}

theorem closed_finite (k H : ℕ) : IsClosed (finiteFactors k H) := by
  classical
  let B : Finset (Finset ℕ) := (Icc 1 H : Finset ℕ).powerset.filter (fun S : Finset ℕ => (S:Set ℕ).IsAPOfLengthFree k)
  let E := fun (S : Finset ℕ) => ⋂ n : Fin (H+1),{c : ℝ | (r k n.val:ℝ) ≤ c*count (S:Set ℕ) n.val}
  have closed (S : Finset ℕ) : IsClosed (E S) :=
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.mul continuous_const)
  have eq : finiteFactors k H = ⋃ S∈B,E S := by
    ext c
    simp only [finiteFactors,Set.mem_setOf_eq,Set.mem_iUnion,E,Set.mem_iInter,B,mem_filter,mem_powerset]
    constructor
    · rintro ⟨S,site,safe,bound⟩; exact ⟨S,⟨site,safe⟩,fun i => bound i.val (by omega)⟩
    · rintro ⟨S,⟨site,safe⟩,bound⟩; exact ⟨S,site,safe,fun n hn => bound ⟨n,by omega⟩⟩
  rw [eq]
  exact isClosed_biUnion_finset (fun S _ => closed S)

theorem closed_attainable {k : ℕ} (hk : 3≤k) : IsClosed (attainable k) := by
  have eq : attainable k=⋂ H,finiteFactors k H := by
    ext c; simp only [Set.mem_iInter]; exact uniform_factor_iff hk c
  rw [eq]; exact isClosed_iInter (closed_finite k)

private theorem one_le {k : ℕ} (hk : 3≤k) {c : ℝ} (mem : c∈attainable k) : 1≤c := by
  obtain ⟨A,_,_,bound⟩ := mem
  have minR : 1≤r k 1 := ProgressionProduct.full_short (by omega) (by omega)
  have lim : count A 1 ≤ 1 := by
    calc
      count A 1 ≤ (Icc 1 1 : Finset ℕ).card := card_le_card (fun x hx => mem_Icc.mpr (in_prefix.mp hx).1)
      _ = 1 := by decide
  have h : (1:ℝ) ≤ c*count A 1 := (by exact_mod_cast minR : (1:ℝ) ≤ r k 1).trans (bound 1)
  by_cases z : count A 1 = 0
  · norm_num [z] at h
  · have one : count A 1=1 := by omega
    simpa [one] using h

theorem four_attainable {k : ℕ} (hk : 3≤k) : (4:ℝ) ∈ attainable k := by
  obtain ⟨A,inf,safe,bound,_,_⟩ := universal_envelope hk
  exact ⟨A,inf,safe,fun n => by exact_mod_cast bound n⟩

noncomputable def bestFactor (k : ℕ) : ℝ := sInf (attainable k)

theorem best_is_attained {k : ℕ} (hk : 3≤k) : IsLeast (attainable k) (bestFactor k) := by
  have nonempty : (attainable k).Nonempty := ⟨4,four_attainable hk⟩
  have below : BddBelow (attainable k) := ⟨1,fun _ hx => one_le hk hx⟩
  exact ⟨(closed_attainable hk).csInf_mem nonempty below,fun _ hx => csInf_le below hx⟩

theorem best_range {k : ℕ} (hk : 3≤k) : 1 ≤ bestFactor k ∧ bestFactor k ≤ 4 :=
  ⟨one_le hk (best_is_attained hk).1,(best_is_attained hk).2 (four_attainable hk)⟩

#print axioms best_is_attained
#print axioms best_range
end Erdos142PrefixCompactness
