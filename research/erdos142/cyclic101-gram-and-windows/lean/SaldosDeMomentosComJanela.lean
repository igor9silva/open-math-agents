import ModelosCiclicosComJanela

namespace Erdos142WindowBound
open Finset Erdos142Gram101 Erdos142SignedLedger
set_option maxHeartbeats 1500000

structure Receipts where
  gramPacked : ℕ→ℤ
  gramMass : ℕ→ℤ
  extPacked : ℕ→ℤ
  extMass : ℕ→ℤ
  otherPacked : ℤ
  otherMass : ℤ

def receiptTest (xs : List (Term 437)) (encoded size : ℤ) : Bool :=
  decide (value xs place=encoded ∧ mass xs=size)

theorem combine_rows {k : ℕ} (rows : Fin k → List (Term 437)) (enc size : ℕ→ℤ)
    (ok : ∀ i,receiptTest (rows i) (enc i.val) (size i.val)=true) :
    value (List.ofFn rows).flatten place=sumN k enc ∧ mass (List.ofFn rows).flatten=sumN k size := by
  constructor
  · rw [value_rows,←sumFin]
    exact sum_congr rfl (fun i _ => (of_decide_eq_true (ok i)).1)
  · rw [mass_rows,←sumFin]
    exact sum_congr rfl (fun i _ => (of_decide_eq_true (ok i)).2)

theorem cancel_from_receipts (D : Model) (R : Receipts)
    (gram : ∀ q:Fin 101,receiptTest (D.squares q.val) (R.gramPacked q.val) (R.gramMass q.val)=true)
    (ext : ∀ j:Fin 20,receiptTest (D.extensions j) (R.extPacked j.val) (R.extMass j.val)=true)
    (tail : receiptTest D.other R.otherPacked R.otherMass=true)
    (total : sumN 101 R.gramPacked + sumN 20 R.extPacked + R.otherPacked=0)
    (small : sumN 101 R.gramMass + sumN 20 R.extMass + R.otherMass<(2^64:ℤ))
    (z : Shape→ℤ) : value D.allTerms z=0 := by
  have s := combine_rows (fun q:Fin 101 => D.squares q.val) R.gramPacked R.gramMass gram
  have e := combine_rows D.extensions R.extPacked R.extMass ext
  have t := of_decide_eq_true tail
  apply balance (B:=(2^64:ℤ))
  · simpa only [Model.allTerms,mass_append,s.2,e.2,t.2] using small
  · simpa only [←place_eq,Model.allTerms,value_append,s.1,e.1,t.1] using total

#print axioms cancel_from_receipts
end Erdos142WindowBound
