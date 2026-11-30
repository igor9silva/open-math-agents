import CortesCompactosDosOtimos23Parte0
import CortesCompactosDosOtimos23Parte1
import CortesCompactosDosOtimos23Parte2
import CortesCompactosDosOtimos23Parte3
import CortesCompactosDosOtimos23Parte4
import CortesCompactosDosOtimos23Parte5
import CortesCompactosDosOtimos23Parte6
import CortesCompactosDosOtimos23Parte7
import CortesCompactosDosOtimos23Parte8
import CortesCompactosDosOtimos23Parte9
import CortesCompactosDosOtimos23Parte10
import CortesCompactosDosOtimos23Parte11
import CortesCompactosDosOtimos23Parte12
import CortesCompactosDosOtimos23Parte13
import ClassificacaoFinitaDaDiagonal

namespace Erdos142OptimizerSearch
open Finset Erdos142CompositeFinite Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 0
set_option maxRecDepth 22000

private def groups : List (List (ℕ×ℕ)) := [CortesCompactosDosOtimos23Parte0.pairs,CortesCompactosDosOtimos23Parte1.pairs,CortesCompactosDosOtimos23Parte2.pairs,CortesCompactosDosOtimos23Parte3.pairs,CortesCompactosDosOtimos23Parte4.pairs,CortesCompactosDosOtimos23Parte5.pairs,CortesCompactosDosOtimos23Parte6.pairs,CortesCompactosDosOtimos23Parte7.pairs,CortesCompactosDosOtimos23Parte8.pairs,CortesCompactosDosOtimos23Parte9.pairs,CortesCompactosDosOtimos23Parte10.pairs,CortesCompactosDosOtimos23Parte11.pairs,CortesCompactosDosOtimos23Parte12.pairs,CortesCompactosDosOtimos23Parte13.pairs]
theorem listed_23 : Classified 23 := by
  apply classify_by_placements (p:=23) (A:=14) (cases:=groups.flatten) (by decide)
  · exact by decide +kernel
  · intro z hz;obtain ⟨batch,idx,mem⟩:=List.mem_flatten.mp hz
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at idx
    rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact CortesCompactosDosOtimos23Parte0.checked z mem
    · exact CortesCompactosDosOtimos23Parte1.checked z mem
    · exact CortesCompactosDosOtimos23Parte2.checked z mem
    · exact CortesCompactosDosOtimos23Parte3.checked z mem
    · exact CortesCompactosDosOtimos23Parte4.checked z mem
    · exact CortesCompactosDosOtimos23Parte5.checked z mem
    · exact CortesCompactosDosOtimos23Parte6.checked z mem
    · exact CortesCompactosDosOtimos23Parte7.checked z mem
    · exact CortesCompactosDosOtimos23Parte8.checked z mem
    · exact CortesCompactosDosOtimos23Parte9.checked z mem
    · exact CortesCompactosDosOtimos23Parte10.checked z mem
    · exact CortesCompactosDosOtimos23Parte11.checked z mem
    · exact CortesCompactosDosOtimos23Parte12.checked z mem
    · exact CortesCompactosDosOtimos23Parte13.checked z mem
  · intro H u c within fit hit size run
    have sl := short_slope (p:=23) (s:=5) (d:=5) (by decide) (by decide) within hit run
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (slope_overflows (by decide) (by decide) run sl).elim

#print axioms listed_23
end Erdos142OptimizerSearch
