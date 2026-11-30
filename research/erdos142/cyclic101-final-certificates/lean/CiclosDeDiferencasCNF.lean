import Mathlib.Data.Int.Basic
import Mathlib.Data.Bool.Basic
import Std.Sat.CNF.Basic

/-! A clause over Boolean threshold variables follows from valid integer
difference constraints if falsifying its literals closes a negative cycle.
The producer of the cycle and the chosen threshold labels are untrusted. -/
namespace Erdos142DifferenceClauses
open Std.Sat

structure Edge where
  src : ℕ
  dst : ℕ
  cost : ℤ
deriving DecidableEq, Inhabited

def Edge.Holds (e : Edge) (p : ℕ → ℤ) := p e.dst ≤ p e.src + e.cost

instance (e : Edge) (p : ℕ → ℤ) : Decidable (e.Holds p) := Int.decLe _ _

def Edge.opposite (e : Edge) : Edge := ⟨e.dst,e.src,-e.cost-1⟩

theorem opposite_iff (e : Edge) (p : ℕ → ℤ) : e.opposite.Holds p ↔ ¬e.Holds p := by
  simp only [Edge.opposite,Edge.Holds]
  omega

def assignment (key : ℕ → Edge) (p : ℕ → ℤ) (i : ℕ) := decide ((key i).Holds p)

def falseEdge (key : ℕ → Edge) (lit : ℕ × Bool) :=
  if lit.2 then (key lit.1).opposite else key lit.1

private theorem edge_of_false {key : ℕ → Edge} {p : ℕ → ℤ} {c : CNF.Clause ℕ}
    (none : c.eval (assignment key p)=false) (lit : ℕ × Bool) (hc : lit∈c) :
    (falseEdge key lit).Holds p := by
  have h := List.any_eq_false.mp none lit hc
  rcases lit with ⟨i,b⟩
  cases b <;> simpa [assignment,falseEdge,opposite_iff] using h

def joins (u v : ℕ) : List Edge → Bool
  | [] => decide (u=v)
  | e::es => decide (u=e.src) && joins e.dst v es

def weight : List Edge → ℤ
  | [] => 0
  | e::es => e.cost+weight es

private theorem walk_bound {p : ℕ → ℤ} (es : List Edge) (u v : ℕ)
    (joined : joins u v es=true) (ok : ∀e∈es,e.Holds p) :
    p v ≤ p u + weight es := by
  induction es generalizing u with
  | nil =>
    have eq : u=v := by simpa [joins] using joined
    subst u
    simp [weight]
  | cons e es ih =>
    obtain ⟨eq,hj⟩ : u=e.src ∧ joins e.dst v es=true := by
      simpa only [joins,Bool.and_eq_true,decide_eq_true_eq] using joined
    have head := ok e (by simp)
    have tail := ih e.dst hj (fun f hf => ok f (by simp [hf]))
    simp only [Edge.Holds] at head
    rw [eq,weight]
    omega

def cycleCheck (base : Edge → Bool) (key : ℕ → Edge) (c : CNF.Clause ℕ)
    (start : ℕ) (es : List Edge) : Bool :=
  joins start start es && decide (weight es<0) &&
    es.all (fun e => base e || c.any (fun lit => decide (e=falseEdge key lit)))

theorem cycle_sound {base : Edge → Bool} {key : ℕ → Edge} {c : CNF.Clause ℕ}
    {start : ℕ} {es : List Edge} (checked : cycleCheck base key c start es=true)
    (p : ℕ → ℤ) (valid : ∀e,base e=true → e.Holds p) :
    c.eval (assignment key p)=true := by
  apply Bool.eq_true_of_not_eq_false
  intro none
  obtain ⟨⟨walk,neg⟩,allowed⟩ := by simpa only [cycleCheck,Bool.and_eq_true] using checked
  have each (e : Edge) (he : e∈es) : e.Holds p := by
    have seen := List.all_eq_true.mp allowed e he
    simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at seen
    rcases seen with h|⟨lit,hl,eq⟩
    · exact valid e h
    · rw [eq]
      exact edge_of_false none lit hl
  have bound := walk_bound es start start walk each
  have lt : weight es<0 := of_decide_eq_true neg
  omega

#print axioms cycle_sound
end Erdos142DifferenceClauses
