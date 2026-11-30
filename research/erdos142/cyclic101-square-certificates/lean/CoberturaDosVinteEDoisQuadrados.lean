import FiltroTreze101
import ClassificacaoApenasNosMaximos101

/-! A checked exclusion of the remaining normalized quarter words and five
explicit exceptions suffice for the unrestricted dense-square slice. -/
namespace Erdos142TwentyTwoSquares
open Finset Erdos142QuarterAtlas Erdos142Reduction Erdos142BitSliced Erdos142DenseHalves
open Erdos142Streaming Erdos142ParallelSets Erdos142AffineNormal Erdos142ClassOrbits
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

private def heavy (page : ℕ) :=
  let sums := addPlanes (tally.planes (mixedCol 18 7 page)) (maskWeight [true,false,true] (allWord 18)) 0
  sums.getD 4 0

def required (page : ℕ) := if bitmap10 page=0 then 0 else bitmap10 page &&& heavy page

theorem required_word (A : Finset G) (safe : Free A) (many : 11 ≤ (quarter∩A).card)
    (least : ∀ h : Fin 25, quarterWord A ≤ rotate25 (quarterWord A) h.val) :
    (required (quarterWord A / 2^18)).testBit (quarterWord A % 2^18) = true := by
  have base := inTab10 A safe (by omega) least
  let p := quarterWord A/2^18
  let j := quarterWord A%2^18
  have row := actual_row (k:=18) (b:=7) (by decide) [true,false,true] (by decide) A safe
    (by change 16≤(quarter∩A).card+5; omega) least
  change (((heavy p &&& _) &&& _).testBit j)=true at row
  rw [Nat.testBit_and,Nat.testBit_and] at row
  have high := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1).1
  change (bitmap10 p).testBit j=true at base
  have nonzero : bitmap10 p≠0 := by intro h; simp [h] at base
  change (required p).testBit j=true
  simp [required,nonzero,base,high]

def selectedWords : List ℕ := [583397,1279737,1335759,1481521,2385369]

def otherRequired (page : ℕ) :=
  required page ^^^ (required page &&& listed 18 page selectedWords)

theorem canonical_is_selected (acc : Ledger 30 21) (verified : covers acc otherRequired=true)
    {A : Finset G} (safe : Free A) (large : 31≤A.card) (many : 22≤(half∩A).card) (dense : 11≤(quarter∩A).card)
    (least : ∀ h : Fin 25, quarterWord A≤rotate25 (quarterWord A) h.val) :
    quarterWord A∈selectedWords := by
  let w:=quarterWord A
  have wb:=word_bounded A
  let p : Fin 128 := ⟨w/2^18,by dsimp [w];omega⟩
  have hit := required_word A safe dense least
  change (required p.val).testBit (w%2^18)=true at hit
  by_cases mask : (listed 18 p.val selectedWords).testBit (w%2^18)=true
  · obtain ⟨v,hv,div,mod_⟩:=locate mask
    have a:=Nat.mod_add_div v (2^18)
    have b:=Nat.mod_add_div w (2^18)
    change v/2^18=w/2^18 at div
    rw [div,mod_] at a
    have vw : v=w := by omega
    change w∈selectedWords
    rwa [←vw]
  · have off : (listed 18 p.val selectedWords).testBit (w%2^18)=false := Bool.eq_false_iff.mpr mask
    have bit : (otherRequired p.val).testBit (w%2^18)=true := by
      rw [otherRequired,Nat.testBit_xor,Nat.testBit_and,hit,off]
      rfl
    have limit := acc.holds p A safe rfl (Erdos142ParallelColors.subset_bit (coverageAt verified p) bit)
    omega

theorem classify_from_remainder {I : Finset (Fin 16)} (acc : Ledger 30 21) (checked : covers acc otherRequired=true)
    (five : ∀ B : Finset G, Free B → 31≤B.card → 22≤(half∩B).card → quarterWord B∈selectedWords → B∈family I)
    (A : Finset G) (safe : Free A) (large : 31≤A.card) (many : 22≤(half∩A).card) : A∈family I := by
  obtain ⟨B,⟨member,best⟩,_⟩:=unique_normal A
  obtain ⟨u,v,nz,eq⟩:=in_orbit.mp member
  have cardB : B.card=A.card := eq ▸ moved_size A u v nz
  have bf : Free B := eq ▸ moved_free safe u v nz
  have q : 22≤qCount B := le_trans many (best_counts best (orbit_symm member)).1
  have h : 11≤hCount B := by have := denser_quarter best; omega
  have big : 31≤B.card := cardB.symm ▸ large
  exact transport_family (five B bf big q (canonical_is_selected acc checked bf big q h (rotation_cut best))) (orbit_symm member)

#print axioms required_word
#print axioms canonical_is_selected
#print axioms classify_from_remainder
end Erdos142TwentyTwoSquares
