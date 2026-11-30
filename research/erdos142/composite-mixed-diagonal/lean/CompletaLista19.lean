import CortesCompactosDosOtimos19Parte0
import CortesCompactosDosOtimos19Parte1
import CortesCompactosDosOtimos19Parte2
import CortesCompactosDosOtimos19Parte3
import CortesCompactosDosOtimos19Parte4
import CortesCompactosDosOtimos19Parte5
import CortesCompactosDosOtimos19Parte6
import CortesCompactosDosOtimos19Parte7
import CortesCompactosDosOtimos19Parte8
import ClassificacaoFinitaDaDiagonal

namespace Erdos142OptimizerSearch
open Finset Erdos142CompositeFinite Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 0
set_option maxRecDepth 22000

private def groups : List (List (ℕ×ℕ)) := [CortesCompactosDosOtimos19Parte0.pairs,CortesCompactosDosOtimos19Parte1.pairs,CortesCompactosDosOtimos19Parte2.pairs,CortesCompactosDosOtimos19Parte3.pairs,CortesCompactosDosOtimos19Parte4.pairs,CortesCompactosDosOtimos19Parte5.pairs,CortesCompactosDosOtimos19Parte6.pairs,CortesCompactosDosOtimos19Parte7.pairs,CortesCompactosDosOtimos19Parte8.pairs]
theorem listed_19 : Classified 19 := by
  apply classify_by_placements (p:=19) (A:=12) (cases:=groups.flatten) (by decide)
  · exact by decide +kernel
  · intro z hz;obtain ⟨batch,idx,mem⟩:=List.mem_flatten.mp hz
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at idx
    rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact CortesCompactosDosOtimos19Parte0.checked z mem
    · exact CortesCompactosDosOtimos19Parte1.checked z mem
    · exact CortesCompactosDosOtimos19Parte2.checked z mem
    · exact CortesCompactosDosOtimos19Parte3.checked z mem
    · exact CortesCompactosDosOtimos19Parte4.checked z mem
    · exact CortesCompactosDosOtimos19Parte5.checked z mem
    · exact CortesCompactosDosOtimos19Parte6.checked z mem
    · exact CortesCompactosDosOtimos19Parte7.checked z mem
    · exact CortesCompactosDosOtimos19Parte8.checked z mem
  · intro H u c within fit hit size run
    have sl := short_slope (p:=19) (s:=5) (d:=3) (by decide) (by decide) within hit run
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (slope_overflows (by decide) (by decide) run sl).elim

#print axioms listed_19
end Erdos142OptimizerSearch
