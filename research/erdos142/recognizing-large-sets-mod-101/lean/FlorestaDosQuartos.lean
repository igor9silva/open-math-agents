import LinhasDoCertificadoDeCores
import PalavraCanonicaDoQuarto

/-! Concatenate independent branching trees for different exact quartic
intersections. The leaf bits retain the initial positive and negative
quartic information, as well as the decisions on that particular path. -/
namespace Erdos142QuarterForest
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas Erdos142ParallelColors
set_option maxHeartbeats 2600000

inductive Forest where
  | root (w : ℕ) (c : Cases)
  | join (lo hi : Forest)

def Forest.size : Forest → ℕ
  | .root _ c => c.size
  | .join lo hi => lo.size+hi.size

def Forest.Has (w : ℕ) : Forest → Prop
  | .root v _ => w=v
  | .join lo hi => lo.Has w ∨ hi.Has w

def initial (w : ℕ) (x : G) (v : Bool) : Bool :=
  let i:=coordinates.idxOf x
  decide (i<25) && (w.testBit i == v)

private theorem index_ok : ∀ x : G,coordinates.idxOf x<25 → point (coordinates.idxOf x)=x := by
  decide +kernel

theorem initial_sound (A : Finset G) (x : G) (v : Bool)
    (h : initial (quarterWord A) x v=true) : decide (x∈A)=v := by
  obtain ⟨lh,val⟩:=Bool.and_eq_true_iff.mp h
  have index : coordinates.idxOf x<25:=of_decide_eq_true lh
  have b := eq_of_beq val
  have digit : (quarterWord A).testBit (coordinates.idxOf x)=decide (x∈A) := by
    rw [Bool.eq_iff_iff,word_bit,index_ok x index];simp [index]
  exact digit.symm.trans b

def Forest.permitted (x : G) (v : Bool) : Forest → ℕ
  | .root w c => if initial w x v then 2^c.size-1 else c.forces x v
  | .join lo hi => splice lo.size (lo.permitted x v) (hi.permitted x v)

theorem Forest.pick (f : Forest) (A : Finset G) (member : f.Has (quarterWord A)) :
    ∃ j<f.size,∀ x v,(f.permitted x v).testBit j=true → decide (x∈A)=v := by
  induction f with
  | root w c =>
    change quarterWord A=w at member
    subst w
    refine ⟨c.locate A,c.locate_lt A,?_⟩
    intro x v h
    by_cases preset : initial (quarterWord A) x v=true
    · exact initial_sound A x v preset
    · exact c.forces_sound A x v (by simpa only [Forest.permitted,if_neg preset] using h)
  | join lo hi l r =>
    rcases member with left|right
    · obtain ⟨j,lt,ok⟩:=l left
      refine ⟨j,by change j<lo.size+hi.size;omega,?_⟩
      intro x v h
      exact ok x v (by simpa only [Forest.permitted,splice_left lt] using h)
    · obtain ⟨j,lt,ok⟩:=r right
      refine ⟨lo.size+j,by change lo.size+j<lo.size+hi.size;omega,?_⟩
      intro x v h
      exact ok x v (by simpa only [Forest.permitted,splice_right] using h)

def Forest.markers (k p : ℕ) : Forest → ℕ
  | .root w _ => if w/2^k=p then 2^(w%2^k) else 0
  | .join lo hi => lo.markers k p ||| hi.markers k p

theorem Forest.has_of_bit (f : Forest) {k w : ℕ}
    (hit : (f.markers k (w/2^k)).testBit (w%2^k)=true) : f.Has w := by
  induction f with
  | root v c =>
    by_cases div : v/2^k=w/2^k
    · have equ : v%2^k=w%2^k := by simpa [Forest.markers,div,Nat.testBit_two_pow] using hit
      have a:=Nat.mod_add_div v (2^k)
      have b:=Nat.mod_add_div w (2^k)
      rw [equ,div] at a
      change w=v;omega
    · simp [Forest.markers,div] at hit
  | join lo hi l r =>
    rw [Forest.markers,Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.imp l r

#print axioms Forest.pick
#print axioms Forest.has_of_bit
end Erdos142QuarterForest
