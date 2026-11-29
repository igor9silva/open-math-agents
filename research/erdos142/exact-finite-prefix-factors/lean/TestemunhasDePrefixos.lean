import FronteirasDePrefixos

namespace Erdos142PrefixWitnesses
open Finset Erdos142Seven Erdos142TernaryAssembly Erdos142PrefixFrontier

theorem safe_witness {k n : ℕ} (hk : 1<k) (S : Finset ℕ) (site : S⊆Icc 1 n)
    (test : ¬containsRun k n S) : (S:Set ℕ).IsAPOfLengthFree k := by
  apply (free_iff hk _).mpr
  intro a d hd run
  have start := run 0 (by omega)
  have stop := (mem_Icc.mp (site (run 1 (by omega)))).2
  simp only [zero_mul,add_zero,mem_coe] at start
  simp only [one_mul] at stop
  exact test ⟨a,start,d,mem_Icc.mpr ⟨hd,by omega⟩,fun i hi => run i (mem_range.mp hi)⟩

theorem counted {S : Finset ℕ} (positive : ∀ x∈S,0<x) (n : ℕ) :
    count (S:Set ℕ) n=(S.filter (·≤n)).card := by
  unfold count
  congr 1
  ext x
  simp only [in_prefix,mem_filter,mem_coe]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨positive x h.1,h.2⟩,h.1⟩⟩

end Erdos142PrefixWitnesses
