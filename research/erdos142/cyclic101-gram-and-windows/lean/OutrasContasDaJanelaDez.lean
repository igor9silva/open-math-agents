import SaldosDaJanelaDez

namespace Erdos142Window42
open Erdos142Gram101 Erdos142WindowBound Erdos142LocalMoments Erdos142SignedLedger
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem zeroChecked : model.zeroRow=true := by decide +kernel
theorem corrChecked : model.corrTest=true := by decide +kernel
theorem extSums : ∀ j:Fin 20,receiptTest (model.extensions j) (receipts.extPacked j.val) (receipts.extMass j.val)=true := by decide +kernel
theorem otherSum : receiptTest model.other receipts.otherPacked receipts.otherMass=true := by decide +kernel
theorem totalSum : sumN 101 receipts.gramPacked + sumN 20 receipts.extPacked + receipts.otherPacked=0 := by decide +kernel
theorem totalSmall : sumN 101 receipts.gramMass + sumN 20 receipts.extMass + receipts.otherMass<(2^64:ℤ) := by decide +kernel
theorem labelsChecked : pieces.all (fun t => decide (t.mask<2^10) && witness rep (sites 10 t.mask) t.affine)=true := by decide +kernel
theorem stepsChecked : steps.all (fun s => decide (s.1+3*s.2<10 ∧ (s.2:K)≠0))=true := by decide +kernel
theorem upperChecked : (∑ i : Shape,max 0 (model.residual i)) < -model.multiplier 0-bound := by
  let f (i : ℕ) := max 0 (model.residual ⟨i%437,Nat.mod_lt _ (by decide)⟩)
  have eq (i : Shape) : max 0 (model.residual i)=f i.val := by
    simp only [f,Nat.mod_eq_of_lt i.isLt]
  simp_rw [eq]
  rw [sumFin 437 f]
  decide +kernel
#print axioms upperChecked

end Erdos142Window42
