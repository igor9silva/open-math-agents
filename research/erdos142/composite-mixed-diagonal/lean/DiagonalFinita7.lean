import ArvoreDiagonal7Parte0
import ArvoreDiagonal7Parte1
import ArvoreDiagonal7Parte2
import ArvoreDiagonal7Parte3
import FechoFinitoDaDiagonal

namespace Erdos142CompositeFinite
open Erdos142DomainProof Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private def groups : List (List (ℕ×ℕ)) := [ArvoreDiagonal7Parte0.pairs,ArvoreDiagonal7Parte1.pairs,ArvoreDiagonal7Parte2.pairs,ArvoreDiagonal7Parte3.pairs]
theorem verified_7 : w₂ 9 9=59 := by
  apply diagonal_by_placements (p:=7) (A:=20) (cases:=groups.flatten) (by decide) (by decide)
  · exact by decide +kernel
  · intro z hz;obtain ⟨batch,idx,mem⟩:=List.mem_flatten.mp hz
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at idx
    rcases idx with rfl|rfl|rfl|rfl
    · exact ArvoreDiagonal7Parte0.checked z mem
    · exact ArvoreDiagonal7Parte1.checked z mem
    · exact ArvoreDiagonal7Parte2.checked z mem
    · exact ArvoreDiagonal7Parte3.checked z mem
  · intro H u c within fit hit budget run
    omega

#print axioms verified_7
end Erdos142CompositeFinite
