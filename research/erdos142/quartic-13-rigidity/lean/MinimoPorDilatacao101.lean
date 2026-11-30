import PalavraCanonicaDoQuarto

/-! Choose a minimum among the actual rotations of the given set. This
retains its identity as well as its cardinality and residue overlap. -/
namespace Erdos142QuarticRigidity
open Finset Erdos142QuarterAtlas Erdos142DenseHalves Erdos142Reduction

def turned (A : Finset G) (j : Fin 25) :=
  pull A ((16:G)^j.val) 0 (pow_ne_zero _ (by decide))

private theorem addition_closed : ∀ j k : Fin 25,∃ l : Fin 25,
    (16:G)^j.val*(16:G)^k.val=(16:G)^l.val := by decide +kernel

private theorem closed_turns (A : Finset G) (j k : Fin 25) :
    ∃ l : Fin 25,turned (turned A j) k=turned A l := by
  obtain ⟨l,hl⟩:=addition_closed j k
  refine ⟨l,?_⟩
  ext x
  simp only [turned,mem_pull,add_zero,←mul_assoc,hl]

private theorem turns_word (A : Finset G) (h : Fin 25) :
    ∃ k : Fin 25,quarterWord (turned A k)=rotate25 (quarterWord A) h.val := by
  let r : Fin 25 := ⟨(25-h.val)%25,Nat.mod_lt _ (by decide)⟩
  refine ⟨r,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<25
  · rw [rotated_bit (word_bounded A) h.isLt hi,Bool.eq_iff_iff,word_bit,word_bit]
    have loc : (i+25-h.val)%25=(i+r.val)%25 := by dsimp [r];omega
    rw [loc,turned,mem_pull,add_zero,←rotation_facts.2.1 r ⟨i,hi⟩]
    simp [hi,Nat.mod_lt _ (by decide : 0<25)]
  · have high : 2^25≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((word_bounded _).trans_le high),
      Nat.testBit_lt_two_pow ((rotation_bounded (word_bounded A) _).trans_le high)]

theorem least_physical_turn (A : Finset G) :
    ∃ j : Fin 25,∀ h : Fin 25,
      quarterWord (turned A j)≤rotate25 (quarterWord (turned A j)) h.val := by
  classical
  let P (w : ℕ) := ∃ j : Fin 25, quarterWord (turned A j)=w
  have exists_ : ∃ w,P w := ⟨_,0,rfl⟩
  obtain ⟨j,hj⟩:=Nat.find_spec exists_
  refine ⟨j,fun h => ?_⟩
  obtain ⟨k,hk⟩:=turns_word (turned A j) h
  obtain ⟨l,hl⟩:=closed_turns A j k
  rw [hj]
  apply Nat.find_min' exists_
  exact ⟨l,(congrArg quarterWord hl).symm.trans (hk.trans (congrArg (fun w => rotate25 w h.val) hj))⟩

theorem turned_overlap (A : Finset G) (j : Fin 25) : (quarter∩turned A j).card=(quarter∩A).card := by
  have stable : ∀ k : Fin 25,dilate ((16:G)^k.val) quarter=quarter := by decide +kernel
  simpa only [turned,stable j] using overlap_dilate A quarter ((16:G)^j.val) (pow_ne_zero _ (by decide))

#print axioms least_physical_turn
#print axioms turned_overlap
end Erdos142QuarticRigidity
