import MetadeDensaModulo101

namespace Erdos142UpperThirtySix
open Finset Erdos142Reduction Erdos142DenseHalves

theorem reduce_thirty_seven (A : Finset K) (size : A.card=37) (safe : Free A) :
    ∃ B : Finset K, B.card=37 ∧ Free B ∧ 21≤(half∩B).card ∧ 11≤(quarter∩B).card :=
  quarter_reduction (by decide) (by decide) (by decide) A size safe

#print axioms reduce_thirty_seven
end Erdos142UpperThirtySix
