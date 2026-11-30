import ArvoreDiagonal19Parte0
import ArvoreDiagonal19Parte1
import ArvoreDiagonal19Parte2
import ArvoreDiagonal19Parte3
import ArvoreDiagonal19Parte4
import ArvoreDiagonal19Parte5
import ArvoreDiagonal19Parte6
import ArvoreDiagonal19Parte7
import ArvoreDiagonal19Parte8
import ArvoreDiagonal19Parte9
import ArvoreDiagonal19Parte10
import ArvoreDiagonal19Parte11
import ArvoreDiagonal19Parte12
import ArvoreDiagonal19Parte13
import ArvoreDiagonal19Parte14
import ArvoreDiagonal19Parte15
import ArvoreDiagonal19Parte16
import ArvoreDiagonal19Parte17
import ArvoreDiagonal19Parte18
import ArvoreDiagonal19Parte19
import ArvoreDiagonal19Parte20
import ArvoreDiagonal19Parte21
import ArvoreDiagonal19Parte22
import ArvoreDiagonal19Parte23
import ArvoreDiagonal19Parte24
import ArvoreDiagonal19Parte25
import ArvoreDiagonal19Parte26
import FechoFinitoDaDiagonal

namespace Erdos142CompositeFinite
open Erdos142DomainProof Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 16000

private def groups : List (List (ℕ×ℕ)) := [ArvoreDiagonal19Parte0.pairs,ArvoreDiagonal19Parte1.pairs,ArvoreDiagonal19Parte2.pairs,ArvoreDiagonal19Parte3.pairs,ArvoreDiagonal19Parte4.pairs,ArvoreDiagonal19Parte5.pairs,ArvoreDiagonal19Parte6.pairs,ArvoreDiagonal19Parte7.pairs,ArvoreDiagonal19Parte8.pairs,ArvoreDiagonal19Parte9.pairs,ArvoreDiagonal19Parte10.pairs,ArvoreDiagonal19Parte11.pairs,ArvoreDiagonal19Parte12.pairs,ArvoreDiagonal19Parte13.pairs,ArvoreDiagonal19Parte14.pairs,ArvoreDiagonal19Parte15.pairs,ArvoreDiagonal19Parte16.pairs,ArvoreDiagonal19Parte17.pairs,ArvoreDiagonal19Parte18.pairs,ArvoreDiagonal19Parte19.pairs,ArvoreDiagonal19Parte20.pairs,ArvoreDiagonal19Parte21.pairs,ArvoreDiagonal19Parte22.pairs,ArvoreDiagonal19Parte23.pairs,ArvoreDiagonal19Parte24.pairs,ArvoreDiagonal19Parte25.pairs,ArvoreDiagonal19Parte26.pairs]
theorem verified_19 : w₂ 21 21=383 := by
  apply diagonal_by_placements (p:=19) (A:=12) (cases:=groups.flatten) (by decide) (by decide)
  · exact by decide +kernel
  · intro z hz;obtain ⟨batch,idx,mem⟩:=List.mem_flatten.mp hz
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at idx
    rcases idx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ArvoreDiagonal19Parte0.checked z mem
    · exact ArvoreDiagonal19Parte1.checked z mem
    · exact ArvoreDiagonal19Parte2.checked z mem
    · exact ArvoreDiagonal19Parte3.checked z mem
    · exact ArvoreDiagonal19Parte4.checked z mem
    · exact ArvoreDiagonal19Parte5.checked z mem
    · exact ArvoreDiagonal19Parte6.checked z mem
    · exact ArvoreDiagonal19Parte7.checked z mem
    · exact ArvoreDiagonal19Parte8.checked z mem
    · exact ArvoreDiagonal19Parte9.checked z mem
    · exact ArvoreDiagonal19Parte10.checked z mem
    · exact ArvoreDiagonal19Parte11.checked z mem
    · exact ArvoreDiagonal19Parte12.checked z mem
    · exact ArvoreDiagonal19Parte13.checked z mem
    · exact ArvoreDiagonal19Parte14.checked z mem
    · exact ArvoreDiagonal19Parte15.checked z mem
    · exact ArvoreDiagonal19Parte16.checked z mem
    · exact ArvoreDiagonal19Parte17.checked z mem
    · exact ArvoreDiagonal19Parte18.checked z mem
    · exact ArvoreDiagonal19Parte19.checked z mem
    · exact ArvoreDiagonal19Parte20.checked z mem
    · exact ArvoreDiagonal19Parte21.checked z mem
    · exact ArvoreDiagonal19Parte22.checked z mem
    · exact ArvoreDiagonal19Parte23.checked z mem
    · exact ArvoreDiagonal19Parte24.checked z mem
    · exact ArvoreDiagonal19Parte25.checked z mem
    · exact ArvoreDiagonal19Parte26.checked z mem
  · intro H u c within fit hit budget run
    have sl := clean_slope (p:=19) (s:=5) (d:=3) (by decide) (by decide) within hit run
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact slope_overflows (by decide) (by decide) run sl

#print axioms verified_19
end Erdos142CompositeFinite
