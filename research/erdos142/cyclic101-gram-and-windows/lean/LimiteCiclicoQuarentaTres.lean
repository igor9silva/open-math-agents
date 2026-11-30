import InterpretaCertificadoDeGram
import TodasAsPaginasDasIncidencias

/-! A fully instantiated degree-four sum-of-squares upper bound, independently
replayable by the Lean kernel. -/
namespace Erdos142Gram101
open Erdos142Reduction

/-- Every subset of the cyclic group of order 101 without a nonconstant
four-term arithmetic progression has at most 43 elements. -/
theorem four_free_card_le_43 (A : Finset (ZMod 101)) (safe : Free A) : A.card ≤ 43 :=
  exclude_from_tables A safe corrChecked allGram allExt tailChecked

#print axioms four_free_card_le_43
end Erdos142Gram101
