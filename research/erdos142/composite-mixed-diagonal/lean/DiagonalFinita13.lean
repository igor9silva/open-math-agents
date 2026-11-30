import ArvoreDiagonal13Parte0
import ArvoreDiagonal13Parte1
import ArvoreDiagonal13Parte2
import ArvoreDiagonal13Parte3
import ArvoreDiagonal13Parte4
import ArvoreDiagonal13Parte5
import ArvoreDiagonal13Parte6
import ArvoreDiagonal13Parte7
import ArvoreDiagonal13Parte8
import ArvoreDiagonal13Parte9
import ArvoreDiagonal13Parte10
import FechoFinitoDaDiagonal

namespace Erdos142CompositeFinite
open Erdos142DomainProof Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private def groups : List (List (ℕ×ℕ)) := [ArvoreDiagonal13Parte0.pairs,ArvoreDiagonal13Parte1.pairs,ArvoreDiagonal13Parte2.pairs,ArvoreDiagonal13Parte3.pairs,ArvoreDiagonal13Parte4.pairs,ArvoreDiagonal13Parte5.pairs,ArvoreDiagonal13Parte6.pairs,ArvoreDiagonal13Parte7.pairs,ArvoreDiagonal13Parte8.pairs,ArvoreDiagonal13Parte9.pairs,ArvoreDiagonal13Parte10.pairs]
theorem verified_13 : w₂ 15 15=185 := by
  apply diagonal_by_placements (p:=13) (A:=11) (cases:=groups.flatten) (by decide) (by decide)
  · exact by decide +kernel
  · intro z hz;obtain ⟨batch,idx,mem⟩:=List.mem_flatten.mp hz
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at idx
    rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ArvoreDiagonal13Parte0.checked z mem
    · exact ArvoreDiagonal13Parte1.checked z mem
    · exact ArvoreDiagonal13Parte2.checked z mem
    · exact ArvoreDiagonal13Parte3.checked z mem
    · exact ArvoreDiagonal13Parte4.checked z mem
    · exact ArvoreDiagonal13Parte5.checked z mem
    · exact ArvoreDiagonal13Parte6.checked z mem
    · exact ArvoreDiagonal13Parte7.checked z mem
    · exact ArvoreDiagonal13Parte8.checked z mem
    · exact ArvoreDiagonal13Parte9.checked z mem
    · exact ArvoreDiagonal13Parte10.checked z mem
  · intro H u c within fit hit budget run
    have sl := clean_slope (p:=13) (s:=4) (d:=3) (by decide) (by decide) within hit run
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact slope_overflows (by decide) (by decide) run sl

#print axioms verified_13
end Erdos142CompositeFinite
