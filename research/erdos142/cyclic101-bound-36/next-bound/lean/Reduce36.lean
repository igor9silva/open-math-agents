import MetadeDensaModulo101

namespace Erdos142UpperThirtyFive
open Finset Erdos142Reduction Erdos142DenseHalves

theorem reduce_thirty_six (A : Finset K) (size : A.card=36) (safe : Free A) :
    ∃ B : Finset K, B.card=36 ∧ Free B ∧ 21≤(half∩B).card ∧ 11≤(quarter∩B).card :=
  quarter_reduction (by decide) (by decide) (by decide) A size safe

#print axioms reduce_thirty_six
end Erdos142UpperThirtyFive
