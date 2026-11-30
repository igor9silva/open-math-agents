import CoberturaExecutavel101
import ExemploDoQuartoTreze

/-! The exact coverage obligation for a 32-set containing at least
thirteen nonzero fourth powers in some affine coordinate system. -/
namespace Erdos142DenseThirteen
open Finset Erdos142BitSliced Erdos142ParallelSets Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction Erdos142Streaming

private def heavy (page : ℕ) :=
  let sums := addPlanes (tally.planes (mixedCol 18 7 page)) (maskWeight [true,true] (allWord 18)) 0
  sums.getD 4 0

def required (page : ℕ) := if bitmap12 page=0 then 0 else bitmap12 page &&& heavy page

theorem required_word (A : Finset G) (safe : Free A) (many : 13 ≤ (quarter∩A).card)
    (least : ∀ h : Fin 25, quarterWord A ≤ rotate25 (quarterWord A) h.val) :
    (required (quarterWord A / 2^18)).testBit (quarterWord A % 2^18) = true := by
  have base := inTab12 A safe (by omega) least
  let p := quarterWord A/2^18
  let j := quarterWord A%2^18
  have row := actual_row (k:=18) (b:=7) (by decide) [true,true] (by decide) A safe
    (by change 16≤(quarter∩A).card+3; omega) least
  change (((heavy p &&& _) &&& _).testBit j)=true at row
  rw [Nat.testBit_and,Nat.testBit_and] at row
  have high := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1).1
  change (bitmap12 p).testBit j=true at base
  have nonzero : bitmap12 p≠0 := by intro h; simp [h] at base
  change (required p).testBit j=true
  simp [required,nonzero,base,high]

theorem upper_if_covered (acc : Ledger 31 0) (checked : covers acc required = true)
    (A : Finset G) (safe : Free A) (many : 13 ≤ (quarter∩A).card) : A.card ≤ 31 := by
  obtain ⟨B,bc,bf,_,bq,least⟩ := normalize (k:=0) A rfl safe (Nat.zero_le _) many
  have hit := required_word B bf bq least
  have bound := word_bounded B
  let p : Fin 128 := ⟨quarterWord B/2^18,by omega⟩
  have result := acc.holds p B bf rfl (Erdos142ParallelColors.subset_bit (coverageAt checked p) hit)
  have hsub : quarter∩B ⊆ half∩B :=
    inter_subset_inter (by exact subset_union_left) Subset.rfl
  have hc := card_le_card hsub
  omega

theorem maximum_if_covered (acc : Ledger 31 0) (checked : covers acc required=true) :
    IsGreatest {n : ℕ | ∃ A : Finset G,Free A ∧ 13≤(quarter∩A).card ∧ A.card=n} 31 := by
  obtain ⟨A,safe,sz,q⟩ := Erdos142SquareExamples.attainable_thirteen
  refine ⟨⟨A,safe,by omega,sz⟩,?_⟩
  rintro n ⟨B,bf,bq,rfl⟩
  exact upper_if_covered acc checked B bf bq

#print axioms maximum_if_covered
end Erdos142DenseThirteen
