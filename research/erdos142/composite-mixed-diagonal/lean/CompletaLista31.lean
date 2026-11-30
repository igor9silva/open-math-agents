import CortesCompactosDosOtimos31Parte0
import CortesCompactosDosOtimos31Parte1
import CortesCompactosDosOtimos31Parte2
import CortesCompactosDosOtimos31Parte3
import ClassificacaoFinitaDaDiagonal

namespace Erdos142OptimizerSearch
open Finset Erdos142CompositeFinite Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 0
set_option maxRecDepth 22000

private def groups : List (List (ℕ×ℕ)) := [CortesCompactosDosOtimos31Parte0.pairs,CortesCompactosDosOtimos31Parte1.pairs,CortesCompactosDosOtimos31Parte2.pairs,CortesCompactosDosOtimos31Parte3.pairs]
theorem listed_31 : Classified 31 := by
  apply classify_by_placements (p:=31) (A:=13) (cases:=groups.flatten) (by decide)
  · exact by decide +kernel
  · intro z hz;obtain ⟨batch,idx,mem⟩:=List.mem_flatten.mp hz
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at idx
    rcases idx with rfl|rfl|rfl|rfl
    · exact CortesCompactosDosOtimos31Parte0.checked z mem
    · exact CortesCompactosDosOtimos31Parte1.checked z mem
    · exact CortesCompactosDosOtimos31Parte2.checked z mem
    · exact CortesCompactosDosOtimos31Parte3.checked z mem
  · intro H u c within fit hit size run
    have sl := short_slope (p:=31) (s:=6) (d:=3) (by decide) (by decide) within hit run
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact listed_long_run (by decide) (by decide) (by decide) (by decide) fit hit size.le run sl
      (no_small_cover (by decide) (by decide))

#print axioms listed_31
end Erdos142OptimizerSearch
