import GeometriaParalela101

/-! A coloring of simultaneous full-field search leaves. One bit in a
128-bit block corresponds to one field element on that leaf. -/
namespace Erdos142Packed
open Finset Erdos142Reduction Erdos142BitSliced
open Erdos142ParallelColors (unionWords numeral sameColor)
set_option maxHeartbeats 2000000

structure Sheet where
  possible : ℕ
  planes : List ℕ

def missing (n positive negative : ℕ) (s : Sheet) :=
  let all := fence n 101
  all &&& (all ^^^ s.possible) &&& (all ^^^ negative) &&& (all ^^^ singleWord n positive)

def outOfRange (n cap : ℕ) (s : Sheet) :=
  let all := fence n 101
  s.possible &&& (all ^^^ unionWords (numeral all s.planes) (List.range cap))

def collision (n positive : ℕ) (s : Sheet) (r : G) :=
  let all := fence n 101
  s.possible &&& spin n s.possible r &&&
    sameColor all s.planes (s.planes.map fun w => spin n w r) &&& (all ^^^ pairWord n positive r)

private theorem full_bit {n j : ℕ} (row : j<n) (x : G) : readAt (fence n 101) j x=true := by
  have small := ZMod.val_lt x
  exact (fence_at n 101 j x.val (by decide) row (by omega)).trans (decide_eq_true small)

private theorem bit_and (u v j : ℕ) (x : G) :
    readAt (u &&& v) j x=(readAt u j x && readAt v j x) := Nat.testBit_and _ _ _

private theorem bit_xor (u v j : ℕ) (x : G) :
    readAt (u ^^^ v) j x=(readAt u j x ^^ readAt v j x) := Nat.testBit_xor _ _ _

private theorem bit_zero (j : ℕ) (x : G) : readAt 0 j x=false := by simp [readAt,sample]

private theorem shade_rotated (n j : ℕ) (ws : List ℕ) (r x : G) (row : j<n) :
    place (ws.map fun w => spin n w r) (position j x.val) = place ws (position j (x+r).val) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,place,ih]
    rw [show (spin n w r).testBit (position j x.val) = w.testBit (position j (x+r).val) from
      spin_at _ _ _ _ _ row]

/-- A compatible progression-free set embeds in the set of color labels. -/
theorem sheet_bound {n p z j cap : ℕ} {s : Sheet} {A : Finset G} (row : j<n)
    (known : Known p j A) (excluded : ∀x∈A,readAt z j x=false) (safe : Free A)
    (covered : missing n p z s=0) (budget : outOfRange n cap s=0)
    (separated : ∀r : G,r≠0 → collision n p s r=0) : A.card≤cap := by
  have can {x : G} (hx : x∈A) : readAt s.possible j x=true := by
    cases val : readAt s.possible j x with
    | true => rfl
    | false =>
      have bad:=congrArg (fun w => readAt w j x) covered
      simp only [missing,bit_and,bit_xor,bit_zero,full_bit row,val,excluded _ hx,
        single_absent row safe known hx] at bad
      contradiction
  let shade (x : G) := place s.planes (position j x.val)
  have lt {x : G} (hx : x∈A) : shade x<cap := by
    let colors := unionWords (numeral (fence n 101) s.planes) (List.range cap)
    have hit : readAt colors j x=true := by
      cases val : readAt colors j x with
      | true => rfl
      | false =>
        have bad:=congrArg (fun w => readAt w j x) budget
        change readAt (s.possible &&& (fence n 101 ^^^ colors)) j x=readAt 0 j x at bad
        simp only [bit_and,bit_xor,bit_zero,full_bit row,can hx,val] at bad
        contradiction
    obtain ⟨k,hk,eq⟩ := (Erdos142ParallelColors.union_bit _ _ _).mp hit
    change place s.planes (position j x.val)<cap
    rw [(Erdos142ParallelColors.numeral_bit _ _ _ _ (full_bit row x)).mp eq]
    exact List.mem_range.mp hk
  have inj : Set.InjOn shade (↑A : Set G) := by
    intro x hx y hy eq
    by_contra ne
    let r:=y-x
    have nz : r≠0:=sub_ne_zero.mpr (Ne.symm ne)
    have xy : x+r=y:=by dsimp [r]; abel
    have same : place s.planes (position j x.val)=
        place (s.planes.map fun w => spin n w r) (position j x.val) := by
      rw [shade_rotated _ _ _ _ _ row,xy]
      exact eq
    have matchBit : readAt (sameColor (fence n 101) s.planes
        (s.planes.map fun w => spin n w r)) j x=true :=
      Erdos142ParallelColors.sameColor_bit _ _ _ _ (full_bit row x) same
    have off:=pair_absent row nz safe known hx (xy.symm ▸ hy)
    have bad:=congrArg (fun w => readAt w j x) (separated r nz)
    simp only [collision,bit_and,bit_xor,bit_zero,full_bit row,can hx,spin_at _ _ _ _ _ row,
      xy,can hy,matchBit,off] at bad
    contradiction
  simpa using card_le_card_of_injOn shade (t:=range cap) (fun _ h => mem_range.mpr (lt h)) inj

#print axioms sheet_bound
end Erdos142Packed
