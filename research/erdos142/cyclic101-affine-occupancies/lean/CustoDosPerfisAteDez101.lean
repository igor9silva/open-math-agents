import Mathlib

/-! A pointwise moment inequality for the next quartic density threshold.
It distinguishes a class with ten and a second class with nine from the
case where three classes simultaneously contain at least nine points. -/
namespace Erdos142QuarterCost
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private def yes (b : Bool) : ℕ := b.toNat

def countAt (h a b c d : ℕ) := yes (decide (h≤a)) + yes (decide (h≤b)) +
  yes (decide (h≤c)) + yes (decide (h≤d))

def special (a b c d : ℕ) : Prop :=
  (1≤countAt 10 a b c d ∧ 2≤countAt 9 a b c d) ∨ 3≤countAt 9 a b c d

instance (a b c d : ℕ) : Decidable (special a b c d) := by unfold special;infer_instance

def cost (a b c d : ℤ) : ℤ :=
  let p := 9-a; let q := 9-b; let r := 9-c; let s := 9-d
  p*q + p*r + p*s + q*r + q*s + r*s

private theorem table : ∀ a b c d : Fin 11,
    a.val+b.val+c.val+d.val=30 ∨ a.val+b.val+c.val+d.val=31 →
    ¬special a.val b.val c.val d.val →
    34-((a.val:ℤ)+b.val+c.val+d.val) ≤ cost a.val b.val c.val d.val := by decide +kernel

theorem profile_cost {a b c d : ℕ} (ha : a≤10) (hb : b≤10) (hc : c≤10) (hd : d≤10)
    (sum : a+b+c+d=30 ∨ a+b+c+d=31) (ordinary : ¬special a b c d) :
    34-((a:ℤ)+b+c+d) ≤ cost a b c d :=
  table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ sum ordinary

#print axioms profile_cost
end Erdos142QuarterCost
