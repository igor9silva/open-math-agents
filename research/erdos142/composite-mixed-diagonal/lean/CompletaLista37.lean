import CortesCompactosDosOtimos37Parte0
import ClassificacaoFinitaDaDiagonal

namespace Erdos142OptimizerSearch
open Finset Erdos142CompositeFinite Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 0
set_option maxRecDepth 22000

private def groups : List (List (ℕ×ℕ)) := [CortesCompactosDosOtimos37Parte0.pairs]
theorem listed_37 : Classified 37 := by
  apply classify_by_placements (p:=37) (A:=13) (cases:=groups.flatten) (by decide)
  · exact by decide +kernel
  · intro z hz;obtain ⟨batch,idx,mem⟩:=List.mem_flatten.mp hz
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at idx
    rcases idx with rfl
    · exact CortesCompactosDosOtimos37Parte0.checked z mem
  · intro H u c within fit hit size run
    have sl := short_slope (p:=37) (s:=6) (d:=3) (by decide) (by decide) within hit run
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact listed_long_run (by decide) (by decide) (by decide) (by decide) fit hit size.le run sl
      (no_small_cover (by decide) (by decide))

#print axioms listed_37
end Erdos142OptimizerSearch
