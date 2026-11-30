import ColoracaoDeBlocos101
import PalavraCanonicaDoQuarto

/-! Each leaf may bound either the full field or the intersection with
its nonzero squares. One field rotation certifies a uniform choice in
every block. -/
namespace Erdos142Packed
open Finset Erdos142Reduction Erdos142BitSliced Erdos142DenseHalves
open Erdos142ParallelColors (unionWords numeral sameColor)
set_option maxHeartbeats 2400000

private theorem and_at (u v j : ℕ) (x : G) :
    readAt (u &&& v) j x=(readAt u j x && readAt v j x) := Nat.testBit_and _ _ _
private theorem xor_at (u v j : ℕ) (x : G) :
    readAt (u ^^^ v) j x=(readAt u j x ^^ readAt v j x) := Nat.testBit_xor _ _ _
private theorem zero_at (j : ℕ) (x : G) : readAt 0 j x=false := by simp [readAt,sample]
private theorem all_at {n j : ℕ} (row : j<n) (x : G) : readAt (fence n 101) j x=true := by
  have h:=ZMod.val_lt x
  exact (fence_at n 101 j x.val (by decide) row (by omega)).trans (decide_eq_true h)
private theorem spin_place (n j : ℕ) (ws : List ℕ) (r x : G) (row : j<n) :
    place (ws.map fun w => spin n w r) (position j x.val)=place ws (position j (x+r).val) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,place,ih]
    rw [show (spin n w r).testBit (position j x.val)=w.testBit (position j (x+r).val) from
      spin_at _ _ _ _ _ row]

theorem scoped_bound {n p z scope j cap : ℕ} {s : Sheet} {A S : Finset G} (row : j<n)
    (known : Known p j A) (excluded : ∀x∈A,readAt z j x=false) (safe : Free A)
    (active : ∀x∈S,readAt scope j x=true) (covered : scope &&& missing n p z s=0)
    (budget : outOfRange n cap s=0) (separated : ∀r : G,r≠0 → collision n p s r=0) :
    (S∩A).card≤cap := by
  have can {x : G} (h : x∈S∩A) : readAt s.possible j x=true := by
    obtain ⟨hs,ha⟩:=mem_inter.mp h
    cases val : readAt s.possible j x with
    | true => rfl
    | false =>
      have bad:=congrArg (fun w => readAt w j x) covered
      simp only [missing,and_at,xor_at,zero_at,active _ hs,all_at row,val,excluded _ ha,
        single_absent row safe known ha] at bad
      contradiction
  let shade (x : G) := place s.planes (position j x.val)
  have lt {x : G} (hx : x∈S∩A) : shade x<cap := by
    let colors:=unionWords (numeral (fence n 101) s.planes) (List.range cap)
    have hit : readAt colors j x=true := by
      cases val : readAt colors j x with
      | true => rfl
      | false =>
        have bad:=congrArg (fun w => readAt w j x) budget
        change readAt (s.possible &&& (fence n 101 ^^^ colors)) j x=readAt 0 j x at bad
        simp only [and_at,xor_at,zero_at,all_at row,can hx,val] at bad
        contradiction
    obtain ⟨k,hk,eq⟩ := (Erdos142ParallelColors.union_bit _ _ _).mp hit
    change place s.planes (position j x.val)<cap
    rw [(Erdos142ParallelColors.numeral_bit _ _ _ _ (all_at row x)).mp eq]
    exact List.mem_range.mp hk
  have inj : Set.InjOn shade (↑(S∩A : Finset G) : Set G) := by
    intro x hx y hy eq
    by_contra ne
    let r:=y-x
    have nz : r≠0:=sub_ne_zero.mpr (Ne.symm ne)
    have xy : x+r=y:=by dsimp [r];abel
    have same : place s.planes (position j x.val)=
        place (s.planes.map fun w => spin n w r) (position j x.val) := by
      rw [spin_place _ _ _ _ _ row,xy]
      exact eq
    have matchBit : readAt (sameColor (fence n 101) s.planes
        (s.planes.map fun w => spin n w r)) j x=true :=
      Erdos142ParallelColors.sameColor_bit _ _ _ _ (all_at row x) same
    have off:=pair_absent row nz safe known (mem_inter.mp hx).2 (xy.symm ▸ (mem_inter.mp hy).2)
    have bad:=congrArg (fun w => readAt w j x) (separated r nz)
    simp only [collision,and_at,xor_at,zero_at,all_at row,can hx,spin_at _ _ _ _ _ row,
      xy,can hy,matchBit,off] at bad
    contradiction
  simpa using card_le_card_of_injOn shade (t:=range cap) (fun _ h => mem_range.mpr (lt h)) inj

theorem constant_block {n mask j : ℕ} (row : j<n) (invariant : spin n mask 1=mask) (x : G) :
    readAt mask j x=readAt mask j 0 := by
  have step (a : G) : readAt mask j (a+1)=readAt mask j a := by
    rw [←spin_at n mask j a 1 row,invariant]
  have iter (k : ℕ) : readAt mask j (k:G)=readAt mask j 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,step,ih]
  simpa using iter x.val

def squareBits : ℕ := Erdos142ParallelColors.unionWords (fun i : ℕ => 2^i)
  ((List.range 101).filter fun i => (i:G)∈half)

private theorem squaresSmall : squareBits<base := by decide +kernel
private theorem hasSquareBit : ∀ x : G,x∈half → squareBits.testBit x.val=true := by decide +kernel

def squareScope (n mode : ℕ) := (fence n 101 ^^^ mode) &&& (units n*squareBits)

def sheetChecks (n p z scope cap : ℕ) (s : Sheet) := scope &&& missing n p z s=0 ∧
  outOfRange n cap s=0 ∧ ∀r : G,r≠0 → collision n p s r=0

instance (n p z scope cap : ℕ) (s : Sheet) : Decidable (sheetChecks n p z scope cap s) := by
  unfold sheetChecks;infer_instance

theorem two_caps {n p z j mode m k : ℕ} {g q : Sheet} {A : Finset G} (row : j<n)
    (known : Known p j A) (excluded : ∀x∈A,readAt z j x=false) (safe : Free A)
    (invariant : spin n mode 1=mode) (globalCheck : sheetChecks n p z mode m g)
    (local_ : sheetChecks n p z (squareScope n mode) k q) : A.card ≤ m ∨ (half∩A).card ≤ k := by
  cases side : readAt mode j 0 with
  | true =>
    left
    have active (x : G) (_ : x∈(univ:Finset G)) : readAt mode j x=true :=
      (constant_block row invariant x).trans side
    simpa using scoped_bound row known excluded safe active globalCheck.1 globalCheck.2.1 globalCheck.2.2
  | false =>
    right
    have active (x : G) (hx : x∈half) : readAt (squareScope n mode) j x=true := by
      have small:=ZMod.val_lt x
      have on : readAt (units n*squareBits) j x=true :=
        (stamp_at squaresSmall n j x.val row (by omega)).trans (hasSquareBit x hx)
      simp only [squareScope,and_at,xor_at,all_at row,constant_block row invariant x,side,on]
      decide
    exact scoped_bound row known excluded safe active local_.1 local_.2.1 local_.2.2

#print axioms two_caps
end Erdos142Packed
