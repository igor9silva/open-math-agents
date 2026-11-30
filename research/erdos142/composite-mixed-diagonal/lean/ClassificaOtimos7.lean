import ArvoreDosOtimos7Parte0
import ArvoreDosOtimos7Parte1
import ArvoreDosOtimos7Parte2
import ArvoreDosOtimos7Parte3
import ArvoreDosOtimos7Parte4
import ClassificacaoFinitaDaDiagonal

namespace Erdos142OptimizerSearch
open Finset Erdos142CompositeFinite Erdos142MissingSites Erdos142PrimeRigidity
set_option maxHeartbeats 0
set_option maxRecDepth 22000

private def groups : List (List (ℕ×ℕ)) := [ArvoreDosOtimos7Parte0.pairs,ArvoreDosOtimos7Parte1.pairs,ArvoreDosOtimos7Parte2.pairs,ArvoreDosOtimos7Parte3.pairs,ArvoreDosOtimos7Parte4.pairs]
theorem listed_7 : Classified 7 := by
  apply classify_by_placements (p:=7) (A:=20) (cases:=groups.flatten) (by decide)
  · exact by decide +kernel
  · intro z hz;obtain ⟨batch,idx,mem⟩:=List.mem_flatten.mp hz
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at idx
    rcases idx with rfl|rfl|rfl|rfl|rfl
    · exact ArvoreDosOtimos7Parte0.checked z mem
    · exact ArvoreDosOtimos7Parte1.checked z mem
    · exact ArvoreDosOtimos7Parte2.checked z mem
    · exact ArvoreDosOtimos7Parte3.checked z mem
    · exact ArvoreDosOtimos7Parte4.checked z mem
  · intro H u c within fit hit size run
    omega

#print axioms listed_7
end Erdos142OptimizerSearch
