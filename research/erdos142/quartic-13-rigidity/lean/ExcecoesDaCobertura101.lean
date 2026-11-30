import FiltroTreze101

namespace Erdos142QuarticRigidity
open Finset Erdos142QuarterAtlas Erdos142Reduction Erdos142BitSliced Erdos142DenseHalves
open Erdos142Streaming Erdos142DenseThirteen

def selectedWords : List ℕ := [830383,1506083,1676763,1702345,1879453,2312155,2313179,
  2928029,3369275,3452345,3758931,4807531,5674699]

def otherRequired (page : ℕ) :=
  required page ^^^ (required page &&& listed 18 page selectedWords)

theorem canonical_is_selected (acc : Ledger 30 0) (verified : covers acc otherRequired=true)
    {A : Finset G} (safe : Free A) (large : 31≤A.card) (dense : 13≤(quarter∩A).card)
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
    have sub : quarter∩A⊆half∩A := inter_subset_inter (by exact subset_union_left) Subset.rfl
    have count:=card_le_card sub
    omega

#print axioms canonical_is_selected
end Erdos142QuarticRigidity
