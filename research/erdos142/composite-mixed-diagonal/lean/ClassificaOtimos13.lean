import ArvoreDosOtimos13Parte0
import ArvoreDosOtimos13Parte1
import ArvoreDosOtimos13Parte2
import ArvoreDosOtimos13Parte3
import ArvoreDosOtimos13Parte4
import ArvoreDosOtimos13Parte5
import ArvoreDosOtimos13Parte6
import ArvoreDosOtimos13Parte7
import ArvoreDosOtimos13Parte8
import ArvoreDosOtimos13Parte9
import ArvoreDosOtimos13Parte10
import ArvoreDosOtimos13Parte11
import ArvoreDosOtimos13Parte12
import ClassificacaoFinitaDaDiagonal

namespace Erdos142OptimizerSearch
open Finset Erdos142CompositeFinite Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 0
set_option maxRecDepth 22000

private def groups : List (List (ℕ×ℕ)) := [ArvoreDosOtimos13Parte0.pairs,ArvoreDosOtimos13Parte1.pairs,ArvoreDosOtimos13Parte2.pairs,ArvoreDosOtimos13Parte3.pairs,ArvoreDosOtimos13Parte4.pairs,ArvoreDosOtimos13Parte5.pairs,ArvoreDosOtimos13Parte6.pairs,ArvoreDosOtimos13Parte7.pairs,ArvoreDosOtimos13Parte8.pairs,ArvoreDosOtimos13Parte9.pairs,ArvoreDosOtimos13Parte10.pairs,ArvoreDosOtimos13Parte11.pairs,ArvoreDosOtimos13Parte12.pairs]
theorem listed_13 : Classified 13 := by
  apply classify_by_placements (p:=13) (A:=11) (cases:=groups.flatten) (by decide)
  · exact by decide +kernel
  · intro z hz;obtain ⟨batch,idx,mem⟩:=List.mem_flatten.mp hz
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at idx
    rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ArvoreDosOtimos13Parte0.checked z mem
    · exact ArvoreDosOtimos13Parte1.checked z mem
    · exact ArvoreDosOtimos13Parte2.checked z mem
    · exact ArvoreDosOtimos13Parte3.checked z mem
    · exact ArvoreDosOtimos13Parte4.checked z mem
    · exact ArvoreDosOtimos13Parte5.checked z mem
    · exact ArvoreDosOtimos13Parte6.checked z mem
    · exact ArvoreDosOtimos13Parte7.checked z mem
    · exact ArvoreDosOtimos13Parte8.checked z mem
    · exact ArvoreDosOtimos13Parte9.checked z mem
    · exact ArvoreDosOtimos13Parte10.checked z mem
    · exact ArvoreDosOtimos13Parte11.checked z mem
    · exact ArvoreDosOtimos13Parte12.checked z mem
  · intro H u c within fit hit size run
    have sl := short_slope (p:=13) (s:=4) (d:=3) (by decide) (by decide) within hit run
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact (slope_overflows (by decide) (by decide) run sl).elim

#print axioms listed_13
end Erdos142OptimizerSearch
