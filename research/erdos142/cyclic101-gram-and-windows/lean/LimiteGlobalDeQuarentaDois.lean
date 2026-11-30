import ConclusaoDaJanelaDez
import PaginasDaJanelaDez

namespace Erdos142Window42
open Erdos142Reduction

/-- Every subset of the cyclic group of order 101 that avoids four-term
progressions with nonzero step has at most 42 elements. -/
theorem four_free_card_le_42 (A : Finset (ZMod 101)) (safe : Free A) : A.card ≤ 42 :=
  upper_from_pages allQ allW A safe

#print axioms four_free_card_le_42
end Erdos142Window42
