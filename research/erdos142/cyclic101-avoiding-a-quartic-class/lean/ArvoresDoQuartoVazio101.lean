import CoberturaForaDeUmQuarto101
import ArvoreDeBlocos101

/-! Soundness of a whole-tree upper-bound checker for any of the three
possible anchors when the fourth quartic class is forbidden. -/
namespace Erdos142EmptyTrees
open Finset Erdos142QuarterAtlas Erdos142DenseHalves Erdos142EmptyQuartic
open Erdos142Reduction Erdos142Packed Erdos142ParallelColors
set_option maxHeartbeats 2000000
set_option maxRecDepth 65000

def rootFacts (r : K) (word fixed banned : ℕ) : Prop := ∀x : K,
  (fixed.testBit x.val=true → ∃i:Fin 25,r*point i.val=x ∧ word.testBit i.val=true) ∧
  (banned.testBit x.val=true → x∈dilate 8 quarter ∨
    ∃i:Fin 25,r*point i.val=x ∧ word.testBit i.val=false)
instance (r : K) (w p z : ℕ) : Decidable (rootFacts r w p z) := by
  unfold rootFacts
  infer_instance

def checkSheet (t : Layout) (s : Sheet) : Bool :=
  decide (missing t.rows t.present t.absent s=0 ∧ outOfRange t.rows 30 s=0 ∧
    ∀r : K,r≠0 → collision t.rows t.present s r=0)

def accepts (r : K) (word fixed banned : ℕ) (c : Cases) (s : Sheet) : Bool :=
  decide (rootFacts r word fixed banned) && checkSheet (layout c fixed banned) s

theorem sound (r : K) (nr : r≠0) (w fixed banned : ℕ) (c : Cases) (s : Sheet)
    (ok : accepts r w fixed banned c s=true) (A : Finset K) (safe : Free A)
    (hole : missed A) (key : anchorWord r nr A=w) : A.card≤30 := by
  simp only [accepts,checkSheet,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨facts,cover,budget,separated⟩:=ok
  apply tree_cap c fixed banned _ s 30 rfl cover budget separated A safe
  · intro x marked
    obtain ⟨i,rfl,hit⟩:=(facts x).1 marked
    rw [←key] at hit
    have member := ((word_bit (pull A r 0 nr) i.val).mp hit).2
    simpa only [mem_pull,add_zero] using member
  · intro x member
    cases h : banned.testBit x.val with
    | false => rfl
    | true =>
      exfalso
      rcases (facts x).2 h with inHole | ⟨i,rfl,off⟩
      · have both : x∈dilate 8 quarter∩A := mem_inter.mpr ⟨inHole,member⟩
        rw [show dilate 8 quarter∩A=∅ from card_eq_zero.mp hole] at both
        exact notMem_empty _ both
      · have back : point i.val∈pull A r 0 nr := by simpa only [mem_pull,add_zero] using member
        have yes := (word_bit (pull A r 0 nr) i.val).mpr ⟨i.isLt,back⟩
        change (anchorWord r nr A).testBit i.val=true at yes
        rw [key,off] at yes
        contradiction

#print axioms sound
end Erdos142EmptyTrees
