import TodasAsPalavrasMinimas

/-! An eleven-point population cut on the least quartic words. Used
when the affine second moment yields 22 points in the square template. -/
namespace Erdos142PackedEleven
open Finset Erdos142DenseHalves Erdos142QuarterAtlas Erdos142BitSliced Erdos142ParallelSets
open Erdos142Reduction

def heavyColumn (p : ℕ) :=
  let ws:=addPlanes (tally.planes (mixedCol 18 7 p)) (maskWeight [true,false,true] (allWord 18)) 0
  ws.getD 4 0
def bitmap11 (p : ℕ) := if bitmap10 p=0 then 0 else bitmap10 p &&& heavyColumn p

theorem inTab11 (A : Finset K) (safe : Free A) (many : 11≤(quarter∩A).card)
    (minimal : ∀ h : Fin 25,quarterWord A≤rotate25 (quarterWord A) h.val) :
    (bitmap11 (quarterWord A/2^18)).testBit (quarterWord A%2^18)=true := by
  have base:=inTab10 A safe (by omega) minimal
  let p:=quarterWord A/2^18
  let j:=quarterWord A%2^18
  have top:=actual_row (k:=18) (b:=7) (by decide) [true,false,true] (by decide) A safe
    (by change 16≤(quarter∩A).card+5;omega) minimal
  change (((heavyColumn p &&& _) &&& _).testBit j)=true at top
  rw [Nat.testBit_and,Nat.testBit_and] at top
  have hit:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp top).1).1
  change (bitmap10 p).testBit j=true at base
  have nz : bitmap10 p≠0:=by intro h;simp [h] at base
  change (bitmap11 p).testBit j=true
  simp only [bitmap11,if_neg nz,Nat.testBit_and,base,hit,Bool.true_and]

theorem reduce_thirty_eight (A : Finset K) (sz : A.card=38) (safe : Free A) :
    ∃ B : Finset K,B.card=38 ∧ Free B ∧ 22≤(half∩B).card ∧ 11≤(quarter∩B).card :=
  quarter_reduction (by decide) (by decide) (by decide) A sz safe

#print axioms inTab11
#print axioms reduce_thirty_eight
end Erdos142PackedEleven
