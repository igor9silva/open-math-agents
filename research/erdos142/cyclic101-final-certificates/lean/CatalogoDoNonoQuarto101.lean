import CatalogoDePalavrasMinimas

/-! Exact canonical roots for the unrestricted 31-point classification.
Seven added to a count tests whether at least nine sites were selected.
The full quartic subgroup cannot be selected: 78,79,80,81 lie inside it. -/
namespace Erdos142QuarterAtlas
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142BitSliced Erdos142ParallelSets
set_option maxHeartbeats 2600000

private def bias9 : List Bool := [true,true,true]
def required9 (p : ℕ) := canonicalPage 18 7 p bias9

private theorem fewer_than_all (A : Finset K) (safe : Free A) : (quarter∩A).card<25 := by
  by_contra! high
  have size : quarter.card=25 := by decide
  have eq : quarter∩A=quarter := eq_of_subset_of_card_le inter_subset_left (by omega)
  have sub : quarter⊆A := eq ▸ (inter_subset_right (s₁:=quarter) (s₂:=A))
  exact safe 78 1 (by decide) ⟨sub (by decide),sub (by decide),sub (by decide),sub (by decide)⟩

theorem in_required9 (A : Finset K) (safe : Free A) (many : 9≤(quarter∩A).card)
    (minimum : ∀ h : Fin 25,quarterWord A≤rotate25 (quarterWord A) h.val) :
    (required9 (quarterWord A/2^18)).testBit (quarterWord A%2^18)=true := by
  let w := quarterWord A
  let p := w/2^18
  let j := w%2^18
  let col := mixedCol 18 7 p
  have hj : j<2^18 := Nat.mod_lt _ (by decide)
  have on : (allWord 18).testBit j=true := by
    simpa only [allWord,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using hj
  have digit (i : ℕ) (hi : i<25) : (col i).testBit j=w.testBit i :=
    packed_digit (k:=18) (b:=7) (word_bounded A) hi
  have rep (i : ℕ) (hi : i<25) : (col i).testBit j=decide (point i∈A) := by
    rw [digit i hi,Bool.eq_iff_iff,word_bit]
    simp [hi]
  have clean : (bad col edges).testBit j=false := by
    rw [bad_exact,List.any_eq_false]
    intro e he
    rw [selected_edges A safe rep e he]
    decide
  have counted : tally.sites.filter (fun i => (col i).testBit j)=
      tally.sites.filter (fun i => decide (point i∈A)) :=
    List.filter_congr (fun i hi => rep i (geometry.2.2.2.1 i hi))
  let ws := addPlanes (tally.planes col) (maskWeight bias9 (allWord 18)) 0
  have total : place ws j=(quarter∩A).card+7 := by
    have seven : number bias9=7 := by decide
    simp only [ws,add_exact,count_exact,counted,←selected_count,mask_exact,on,seven,
      Bool.toNat_true,Nat.mul_one,Nat.zero_testBit,Bool.toNat_false,Nat.add_zero]
  have top : (ws.getD 4 0).testBit j=true := by
    rw [←read_plane,total]
    have small := fewer_than_all A safe
    apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt <;> omega
  have selected : (screened 18 7 p bias9).testBit j=true := by
    change ((ws.getD 4 0) &&& (allWord 18 ^^^ bad col edges)).testBit j=true
    rw [Nat.testBit_and,Nat.testBit_xor,top,on,clean]
    decide
  have minimal := minChecks_bit on (word_bounded A) col digit (List.range 25)
    (fun _ h => List.mem_range.mp h) (fun h hh => minimum ⟨h,List.mem_range.mp hh⟩)
  change ((screened 18 7 p bias9) &&& minChecks (allWord 18) col (List.range 25)).testBit j=true
  simp only [Nat.testBit_and,selected,minimal,Bool.true_and]

#print axioms in_required9
end Erdos142QuarterAtlas
