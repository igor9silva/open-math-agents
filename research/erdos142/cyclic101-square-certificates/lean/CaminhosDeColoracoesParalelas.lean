import ColoracoesEmParalelo

/-! Number the leaves of a binary case split from the left. A bitmask
certifies which leaves force a particular residue to be present or absent. -/
namespace Erdos142ParallelColors
open Finset Erdos142Reduction
set_option maxHeartbeats 2300000
set_option maxRecDepth 45000

inductive Cases where
  | stop
  | fork (sites : ℕ) (x : G) (yes no : Cases)

def Cases.size : Cases→ℕ
  | .stop => 1
  | .fork _ _ y n => y.size+n.size

def Cases.locate (A : Finset G) : Cases→ℕ
  | .stop => 0
  | .fork _ x y n => if x∈A then y.locate A else y.size+n.locate A

theorem Cases.locate_lt (c : Cases) (A : Finset G) : c.locate A<c.size := by
  induction c with
  | stop => exact Nat.zero_lt_one
  | fork _ x y n iy ino => dsimp only [Cases.locate,Cases.size];split <;> omega

def splice (width lo hi : ℕ) := (lo%2^width) ||| (hi <<< width)
theorem splice_left {j n : ℕ} (lt : j<n) (lo hi : ℕ) :
    (splice n lo hi).testBit j=lo.testBit j := by simp [splice,Nat.testBit_or,lt,show ¬n≤j by omega]
theorem splice_right (j n lo hi : ℕ) :
    (splice n lo hi).testBit (n+j)=hi.testBit j := by simp [splice,Nat.testBit_or]

/-- A false mask bit merely skips a subtree; it contributes no assertion.
This lets the generator omit work without trusting the subtree summaries. -/
def Cases.forces (z : G) (value : Bool) : Cases→ℕ
  | .stop => 0
  | .fork sites x y n =>
    if sites.testBit z.val then
      let lo:=if x=z ∧ value=true then 2^y.size-1 else y.forces z value
      let hi:=if x=z ∧ value=false then 2^n.size-1 else n.forces z value
      splice y.size lo hi
    else 0

theorem Cases.forces_sound (c : Cases) (A : Finset G) (z : G) (v : Bool)
    (h : (c.forces z v).testBit (c.locate A)=true) : decide (z∈A)=v := by
  induction c with
  | stop => simp [Cases.forces] at h
  | fork sites x y n iy ino =>
    by_cases mark : sites.testBit z.val=true
    · by_cases hx : x∈A
      · simp only [Cases.forces,mark,if_true,Cases.locate,if_pos hx,splice_left (y.locate_lt A)] at h
        by_cases set : x=z ∧ v=true
        · obtain ⟨rfl,rfl⟩:=set
          exact decide_eq_true hx
        · exact iy (by simpa only [if_neg set] using h)
      · simp only [Cases.forces,mark,if_true,Cases.locate,if_neg hx,splice_right] at h
        by_cases set : x=z ∧ v=false
        · obtain ⟨rfl,rfl⟩:=set
          exact decide_eq_false hx
        · exact ino (by simpa only [if_neg set] using h)
    · simp [Cases.forces,mark] at h

def permits (t : Cases) (w : ℕ) (x : G) (v : Bool) :=
  if w.testBit x.val then 2^t.size-1 else t.forces x v

def pathCheck (c : Cases) (t : Batch) (m b : ℕ) (x : G) :=
  (get t.pos x &&& permits c m x true=get t.pos x) ∧
  (get t.neg x &&& permits c b x false=get t.neg x)
instance (c : Cases) (t : Batch) (m b : ℕ) (x : G) : Decidable (pathCheck c t m b x) := by
  unfold pathCheck;infer_instance

theorem subset_bit {s l j : ℕ} (subset : s &&& l=s) (h : s.testBit j=true) : l.testBit j=true := by
  have eq:=congrArg (fun w : ℕ => w.testBit j) subset
  simpa only [Nat.testBit_and,h,Bool.true_and] using eq

theorem tree_bound {t : Batch} {c : Cases} {root excluded cap : ℕ} {S A : Finset G}
    (size : t.ones=2^c.size-1)
    (checked : ∀ x,pathCheck c t root excluded x)
    (must : ∀ x : G,root.testBit x.val=true → x∈A)
    (banned : ∀ x∈A,excluded.testBit x.val=false) (safe : Free A)
    (cover : ∀ x∈S,coverCheck t x=0) (budget : ∀ x∈S,colorCheck t cap x=0)
    (pairs : ∀ x∈S,∀ y∈S,x.val<y.val → pairCheck t x y=0) : (S∩A).card≤cap := by
  let j:=c.locate A
  have live : t.ones.testBit j=true := by simp [size,j,c.locate_lt A]
  have known : Known t j A := by
    intro x h
    have ok:=subset_bit (checked x).1 h
    by_cases preset : root.testBit x.val=true
    · exact must x preset
    · have atLeaf : (c.forces x true).testBit j=true := by simpa only [permits,if_neg preset] using ok
      exact of_decide_eq_true (c.forces_sound A x true atLeaf)
  have out : Excluded t j A := by
    intro x hx
    apply Bool.eq_false_iff.mpr
    intro h
    have ok:=subset_bit (checked x).2 h
    have outside:=banned x hx
    have atLeaf : (c.forces x false).testBit j=true := by simp [permits,outside] at ok;exact ok
    exact of_decide_eq_false (c.forces_sound A x false atLeaf) hx
  exact lane_bound live known out safe cover budget pairs

#print axioms tree_bound
end Erdos142ParallelColors
