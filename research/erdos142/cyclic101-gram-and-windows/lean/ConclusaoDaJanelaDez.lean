import OutrasContasDaJanelaDez
import TodasAsPaginasDasIncidencias

namespace Erdos142Window42
open Finset Erdos142Gram101 Erdos142WindowBound Erdos142LocalMoments Erdos142Reduction Erdos142Gram Erdos142SignedLedger
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
theorem checked_from_pages (allW : ∀ p : Fin 16, allN 64 (fun t => wordOK (64*p.val+t))=true)
    (w : Fin (2^10)) (free : forbidden steps w.val=false) :
    localValue pieces w.val≤bound := by
  have cap : w.val<1024 := w.isLt
  let p : Fin 16 := ⟨w.val/64,by omega⟩
  have yes := allN_true (allW p) (Nat.mod_lt w.val (by decide : 0<64))
  have idx : 64*p.val+w.val%64=w.val := Nat.div_add_mod _ _
  change wordOK (64*p.val+w.val%64)=true at yes
  rw [idx] at yes
  simpa only [wordOK,free,Bool.false_or,decide_eq_true_eq] using yes


theorem upper_from_pages (allQ : ∀ q : Fin 101, Erdos142Window42.gramPage q.val=true)
    (allW : ∀ p : Fin 16,allN 64 (fun t => wordOK (64*p.val+t))=true)
    (A : Finset (ZMod 101)) (safe : Free A) : A.card≤42 := by
  have tests (q : Fin 101) : model.mulTest q.val=true ∧ model.sumTest q.val=true ∧
      receiptTest (model.squares q.val) (receipts.gramPacked q.val) (receipts.gramMass q.val)=true := by
    have ok := allQ q
    obtain ⟨left,last⟩:=Bool.and_eq_true_iff.mp ok
    exact ⟨(Bool.and_eq_true_iff.mp left).1,(Bool.and_eq_true_iff.mp left).2,last⟩
  have shapes (q : Fin 101) : orbitTest q.val=true := by
    have ok := Erdos142Gram101.allGram q
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have extensions (j : Fin 20) : extTest j=true :=
    (Bool.and_eq_true_iff.mp (Erdos142Gram101.allExt j)).1
  have win (T : Finset K) (free : Free T) : -bound*10100 ≤ value (localLedger model.pieces)
      (fun i => count T (rep i)) := by
    apply local_lower rep T free 10 pieces steps bound
    · intro t ht
      obtain ⟨lt,id⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp labelsChecked t ht)
      exact ⟨of_decide_eq_true lt,id⟩
    · intro s hs
      exact of_decide_eq_true (List.all_eq_true.mp stepsChecked s hs)
    · exact checked_from_pages allW
  have result := exclude model A safe bound
    (fun T => squares_nonneg model T zeroChecked Erdos142Window42.corrChecked
      (fun q => (tests q).1) (fun q => (tests q).2.1) shapes)
    extensions win
    (cancel_from_receipts model receipts (fun q => (tests q).2.2)
      extSums otherSum totalSum totalSmall) upperChecked
  change A.card < 43 at result
  omega

#print axioms upper_from_pages
end Erdos142Window42
