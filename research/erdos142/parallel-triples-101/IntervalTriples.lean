import Mathlib

/-! A finite interval search. Every genuine family of starts survives every filter. -/
namespace ParallelTriples.Interval
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def Free (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬(a ∈ A ∧ a+d ∈ A ∧ a+2*d ∈ A ∧ a+3*d ∈ A)

def fits (A : Finset ℕ) (s x : ℕ) : Bool := decide (x ∈ A ∧ x+s ∈ A ∧ x+2*s ∈ A)
def run (s x : ℕ) : ℕ := 2^x ||| 2^(x+s) ||| 2^(x+2*s)
def inside (w : ℕ) (A : Finset ℕ) := ∀ x : ℕ, w.testBit x = true → x ∈ A

theorem enlarged {p s x : ℕ} {A : Finset ℕ} (h : inside p A) (hit : fits A s x = true) :
    inside (p ||| run s x) A := by
  obtain ⟨h0,h1,h2⟩ := of_decide_eq_true hit
  intro y hy
  simp only [run,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hy
  rcases hy with known | ((e|e)|e)
  · exact h _ known
  · exact e ▸ h0
  · exact e ▸ h1
  · exact e ▸ h2

def cap (limit w : ℕ) : Bool := (List.range limit).all fun j =>
  let d := j+1
  let pair := w &&& (w >>> d)
  decide (pair &&& (pair >>> (2*d)) = 0)

theorem allowed {p : ℕ} {A : Finset ℕ} (good : Free A) (h : inside p A) (limit : ℕ) :
    cap limit p = true := by
  apply List.all_eq_true.mpr
  intro j _
  apply decide_eq_true
  apply Nat.eq_of_testBit_eq
  intro a
  simp only [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftRight]
  by_contra bad
  simp only [Bool.not_eq_false, Bool.and_eq_true] at bad
  rcases bad with ⟨⟨b0,b1⟩,b2,b3⟩
  apply good a (j+1) (by omega)
  refine ⟨h _ b0,h _ ?_,h _ ?_,h _ ?_⟩
  · rwa [Nat.add_comm a]
  · rwa [Nat.add_comm a]
  · rwa [show a+3*(j+1) = j+1+(2*(j+1)+a) by omega]

def anyTail (need : ℕ) (f : ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => false
  | x :: xs => decide (need ≤ xs.length+1) && (f x xs || anyTail need f xs)

private theorem tail_hit {n : ℕ} {f : ℕ → List ℕ → Bool} {test : ℕ → Bool}
    (hit : ∀ x tail, test x = true → n ≤ (tail.filter test).length → f x tail = true)
    {l : List ℕ} (many : n+1 ≤ (l.filter test).length) : anyTail (n+1) f l = true := by
  induction l with
  | nil => simp at many
  | cons x tail ih =>
    have bound := List.length_filter_le test (x::tail)
    have ok : n+1 ≤ tail.length+1 := by simp at bound; omega
    simp only [anyTail, decide_eq_true ok, Bool.true_and, Bool.or_eq_true]
    cases e : test x with
    | false =>
      right; apply ih; simpa [List.filter_cons,e] using many
    | true =>
      left; apply hit x tail e
      simp [e] at many
      omega

def explore (limit s : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | n+1, p, l => anyTail (n+1) (fun x tail =>
      let q := p ||| run s x
      explore limit s n q (tail.filter (fun y => cap limit (q ||| run s y)))) l

theorem survives (limit s n p : ℕ) (l : List ℕ) {A : Finset ℕ} (good : Free A)
    (known : inside p A) (many : n ≤ (l.filter (fits A s)).length) :
    explore limit s n p l = true := by
  induction n generalizing p l with
  | zero => rfl
  | succ n ih =>
    apply tail_hit (test := fits A s) _ many
    intro x tail hit rest
    have found := enlarged known hit
    apply ih _ _ found
    rw [List.filter_filter]
    have same : (fun y => fits A s y && cap limit ((p ||| run s x) ||| run s y)) = fits A s := by
      funext y
      cases ht : fits A s y with
      | false => simp
      | true => simpa using allowed good (enlarged found ht) limit
    simpa [same] using rest

def search (width s n : ℕ) :=
  explore ((width-1)/3) s n 0 (List.range (width-2*s))

def count (width s : ℕ) (A : Finset ℕ) :=
  ((List.range (width-2*s)).filter (fits A s)).length

theorem upper {width s n : ℕ} (checked : search width s n = false)
    {A : Finset ℕ} (good : Free A) : count width s A < n := by
  by_contra! h
  have yes := survives ((width-1)/3) s n 0 (List.range (width-2*s)) good
    (by intro x hx; simp at hx) h
  change search width s n = true at yes
  simp [checked] at yes

#print axioms upper
end ParallelTriples.Interval
