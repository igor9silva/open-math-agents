import MatematicaDaTabelaDeGram

/-! Integer row receipts are reconciled before applying the inequality to
a hypothetical 44-element set. -/
namespace Erdos142Gram101
open Finset Erdos142Gram Erdos142SignedLedger Erdos142AffinePatterns Erdos142Reduction
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

theorem receipts_cancel (pages : ∀ q:Fin 101,gramPage q.val=true)
    (extensions : ∀ j,extPage j=true) (tail : tailBalance=true) (z : Shape → ℤ) :
    value ledger z = 0 := by
  have gp (q : Fin 101) : value (gramRow q.val) place = gramPacked.getD q.val 0 ∧
      mass (gramRow q.val) = gramMass.getD q.val 0 :=
    of_decide_eq_true ((gram_parts q (pages q)).2.2.2)
  have ep (j : Fin 20) : value (extRow j) place = extPacked.getD j.val 0 ∧
      mass (extRow j) = extMass.getD j.val 0 :=
    of_decide_eq_true ((Bool.and_eq_true_iff.mp (extensions j)).2)
  have tl := of_decide_eq_true tail
  have gm : mass (List.ofFn (fun q : Fin 101 => gramRow q.val)).flatten =
      sumN 101 (fun i => gramMass.getD i 0) := by
    rw [mass_rows,←sumFin]
    exact sum_congr rfl (fun q _ => (gp q).2)
  have em : mass (List.ofFn extRow).flatten = sumN 20 (fun i => extMass.getD i 0) := by
    rw [mass_rows,←sumFin]
    exact sum_congr rfl (fun j _ => (ep j).2)
  have gv : value (List.ofFn (fun q : Fin 101 => gramRow q.val)).flatten place =
      sumN 101 (fun i => gramPacked.getD i 0) := by
    rw [value_rows,←sumFin]
    exact sum_congr rfl (fun q _ => (gp q).1)
  have ev : value (List.ofFn extRow).flatten place = sumN 20 (fun i => extPacked.getD i 0) := by
    rw [value_rows,←sumFin]
    exact sum_congr rfl (fun j _ => (ep j).1)
  apply balance (B:=(2^64:ℤ))
  · rw [ledger,mass_append,mass_append,gm,em,tl.2]
    decide +kernel
  · rw [←funext place_eq,ledger,value_append,value_append,gv,ev,tl.1]
    decide +kernel

theorem exclude_from_tables (A : Finset K) (safe : Free A)
    (corrOk : correlationTest=true) (pages : ∀ q:Fin 101,gramPage q.val=true)
    (extensions : ∀ j,extPage j=true) (tail : tailBalance=true) : A.card≤43 := by
  by_contra! large
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (s:=A) (show 44≤A.card by omega)
  have safeT : Free T := fun a d nz ⟨h0,h1,h2,h3⟩ => safe a d nz ⟨sub h0,sub h1,sub h2,sub h3⟩
  let z (i : Shape) := count T (rep i)
  have pos := table_gram_nonneg T corrOk pages
  have closed := receipts_cancel pages extensions tail z
  have zero : value (List.ofFn extRow).flatten z=0 := by
    rw [value_rows]
    exact sum_eq_zero (fun j _ => table_extensions_zero T sz j (extensions j))
  have emptyRep : rep 0=∅ := by decide +kernel
  have apRep : rep 20=({0,1,2,3}:Finset K) := by decide +kernel
  have empty : z 0=10100 := by simp only [z,emptyRep,count_empty]
  have ap : z 20=0 := by simp only [z,apRep,count_ap T safeT]
  have forced : multiplier 0 = -3294000000000 := by decide +kernel
  have last : value tailRow z = 3294000000000*10100 - ∑ i, residual i * z i := by
    rw [tailRow,value_cons,value_cons,value_row]
    change (-multiplier 0)*z 0+((-multiplier 1)*z 20+∑ i : Shape,(-residual i)*z i)=_
    rw [empty,ap,forced]
    simp only [neg_mul,sum_neg_distrib,mul_zero,zero_add,neg_neg,sub_eq_add_neg]
  have upper := signed_bound univ z residual 10100 (fun i _ => count_range T (rep i))
  have num : (∑ i : Shape,max 0 (residual i))=1420647686825 := by
    change (∑ i : Fin 437,max 0 (signed 64 i.val residualData))=_
    rw [sumFin 437 (fun t => max 0 (signed 64 t residualData))]
    decide +kernel
  rw [num] at upper
  rw [ledger,value_append,value_append,zero,last] at closed
  change 0 ≤ value (List.ofFn (fun q : Fin 101 => gramRow q.val)).flatten z at pos
  omega

#print axioms exclude_from_tables
end Erdos142Gram101
