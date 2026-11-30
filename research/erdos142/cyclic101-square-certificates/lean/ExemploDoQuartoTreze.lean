import ExemplosEmPalavras101

/-! An explicit 31-point set with thirteen nonzero fourth powers mod 101. -/
namespace Erdos142SquareExamples
open Erdos142Reduction Erdos142DenseHalves Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 75000

theorem attainable_thirteen : ∃ A : Finset K,Free A ∧ A.card=31 ∧ (quarter∩A).card=13 := by
  refine ⟨decoded 0xe90128100041514722972402e,decode_free (by decide +kernel),by decide +kernel,by decide +kernel⟩

#print axioms attainable_thirteen
end Erdos142SquareExamples
