import ArvoreDeBlocos101
import FlorestaDosQuartos

/-! Numeric root literals describe the exact intersection with the
multiplicative subgroup of fourth powers in the 101-element field. -/
namespace Erdos142Packed
open Finset Erdos142Reduction Erdos142QuarterAtlas
open Erdos142QuarterForest (initial initial_sound)
open Erdos142ParallelColors (Cases)

def rootFacts (w p z : ℕ) := ∀ x : G,
  (p.testBit x.val=true → initial w x true=true) ∧
  (z.testBit x.val=true → initial w x false=true)

instance (w p z : ℕ) : Decidable (rootFacts w p z) := by unfold rootFacts; infer_instance

theorem root_cap (w p z : ℕ) (c : Cases) (t : Layout) (s : Sheet) (cap : ℕ)
    (facts : rootFacts w p z) (paths : layout c p z=t)
    (covered : missing t.rows t.present t.absent s=0) (budget : outOfRange t.rows cap s=0)
    (separated : ∀r : G,r≠0 → collision t.rows t.present s r=0)
    (A : Finset G) (safe : Free A) (word : quarterWord A=w) : A.card≤cap := by
  apply tree_cap c p z t s cap paths covered budget separated A safe
  · intro x hx
    exact of_decide_eq_true (initial_sound A x true (word ▸ (facts x).1 hx))
  · intro x hx
    apply Bool.eq_false_iff.mpr
    intro hz
    exact of_decide_eq_false (initial_sound A x false (word ▸ (facts x).2 hz)) hx

#print axioms root_cap
end Erdos142Packed
