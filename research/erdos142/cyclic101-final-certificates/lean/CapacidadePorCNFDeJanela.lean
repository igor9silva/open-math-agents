import ContagensDeJanelaParaCNF
import Std.Tactic.BVDecide.LRAT.Checker

/-! Soundness of the entire window-to-CNF certificate, including blocked
maximizers and exhaustive splits on finitely many Boolean variables. -/
namespace Erdos142WindowClauses
open Finset Std.Sat Std.Tactic.BVDecide Erdos142CyclicWindowCapacity Erdos142DifferenceClauses

inductive Reason where
  | arithmetic (start : ℕ) (steps : List Edge)
  | ap (a d : ℕ)
  | block (D : Finset ℕ)
  | given (lit : ℕ × Bool)
deriving Inhabited

abbrev Cube := List (ℕ × Bool)
def Agrees (value : ℕ → Bool) (C : Cube) := ∀l∈C,value l.1=l.2

def explains (m w k : ℕ) (cap : ℕ → ℕ) (aux : Array Edge) (models : List (Finset ℕ))
    (cube : Cube) (c : CNF.Clause ℕ) : Reason → Bool
  | .arithmetic start steps => cycleCheck (base w k cap) (key w aux) c start steps
  | .ap a d => progression m w a d c
  | .block D => decide (D∈models) && excluded w k D c
  | .given lit => decide (lit∈cube ∧ lit∈c)

def formulaCheck (m w k : ℕ) (cap : ℕ → ℕ) (aux : Array Edge) (models : List (Finset ℕ))
    (cube : Cube) (f : CNF ℕ) (why : Array Reason) : Bool :=
  decide (why.size=f.clauses.size) && (List.finRange f.clauses.size).all fun i =>
    explains m w k cap aux models cube f.clauses[i.val] (why[i.val]?.getD default)

theorem formula_sound {m n k : ℕ} {cap : ℕ → ℕ} {S : Finset ℕ} {aux : Array Edge}
    {models : List (Finset ℕ)} {cube : Cube} {f : CNF ℕ} {why : Array Reason}
    (previous : ∀j<n+1,Bound m j (cap j)) (inside : n+1≤m)
    (fit : S⊆range (n+1)) (safe : Free m S) (size : S.card=k)
    (first : 0∈S) (last : n∈S) (outside : S∉models)
    (chosen : Agrees (assignment (key (n+1) aux) (tallyPrefix S)) cube)
    (checked : formulaCheck m (n+1) k cap aux models cube f why=true) :
    f.Sat (assignment (key (n+1) aux) (tallyPrefix S)) := by
  simp only [formulaCheck,Bool.and_eq_true,List.all_eq_true] at checked
  apply Array.all_eq_true.mpr
  intro i hi
  have h := checked.2 ⟨i,hi⟩ (List.mem_finRange _)
  cases r : (why[i]?.getD default) with
  | arithmetic start steps =>
    rw [r] at h
    exact cycle_sound h (tallyPrefix S) (base_sound previous inside fit safe size first last)
  | ap a d =>
    rw [r] at h
    exact progression_sound aux safe h
  | block D =>
    rw [r] at h
    simp only [explains,Bool.and_eq_true,decide_eq_true_eq] at h
    exact excluded_sound aux size (fun eq=>outside (eq ▸ h.1)) h.2
  | given lit =>
    rw [r] at h
    have mem : lit∈cube ∧ lit∈f.clauses[i] := of_decide_eq_true h
    apply List.any_eq_true.mpr
    exact ⟨lit,mem.2,by simp [chosen lit mem.1]⟩

def cubes : List ℕ → List Cube
  | [] => [[]]
  | x::xs => (cubes xs).flatMap (fun tail => [(x,false)::tail,(x,true)::tail])

theorem chooses (v : ℕ → Bool) (xs : List ℕ) : ∃C∈cubes xs,Agrees v C := by
  induction xs with
  | nil => exact ⟨[],by simp [cubes],by simp [Agrees]⟩
  | cons x xs ih =>
    obtain ⟨tail,ht,agree⟩:=ih
    refine ⟨(x,v x)::tail,List.mem_flatMap.mpr ⟨tail,ht,?_⟩,?_⟩
    · cases v x <;> simp
    · intro l hl
      rcases List.mem_cons.mp hl with rfl|h
      · rfl
      · exact agree _ h

theorem step {m n : ℕ} {cap : ℕ → ℕ} {aux : Array Edge} {models : List (Finset ℕ)}
    {selectors : List ℕ} (previous : ∀j<n+1,Bound m j (cap j)) (inside : n+1≤m)
    (cases_ : ∀C∈cubes selectors,∃ f : CNF ℕ, ∃ why : Array Reason,
      formulaCheck m (n+1) (cap n+1) cap aux models C f why=true ∧ f.Unsat)
    (S : Finset ℕ) (fit : S⊆range (n+1)) (safe : Free m S) :
    S.card≤cap n ∨ S∈models := by
  by_contra! h
  have before:=previous n (by omega)
  have upper:=grows_by_at_most_one before S fit safe
  have sz : S.card=cap n+1 := by omega
  obtain ⟨zero,last⟩:=strict_increase_endpoints before inside S fit safe h.1
  obtain ⟨C,hC,agreement⟩:=chooses (assignment (key (n+1) aux) (tallyPrefix S)) selectors
  obtain ⟨f,why,checked,refutation⟩:=cases_ C hC
  have yes:=formula_sound previous inside fit safe sz zero last h.2 agreement checked
  have no:=refutation (assignment (key (n+1) aux) (tallyPrefix S))
  change f.eval _=true at yes
  rw [yes] at no
  contradiction

theorem bound_of_lrat {m n : ℕ} {cap : ℕ → ℕ} {aux : Array Edge}
    {f : CNF ℕ} {why : Array Reason} {trace : Array LRAT.IntAction}
    (previous : ∀j<n+1,Bound m j (cap j)) (inside : n+1≤m)
    (explained : formulaCheck m (n+1) (cap n+1) cap aux [] [] f why=true)
    (verified : LRAT.check trace f=true) : Bound m (n+1) (cap n) := by
  intro S fits free
  apply (step (selectors:=[]) (models:=[]) (aux:=aux) previous inside ?_ S fits free).resolve_right (by simp)
  intro C hc
  have eq : C=[] := by simpa [cubes] using hc
  subst C
  exact ⟨f,why,explained,LRAT.check_sound trace f verified⟩

#print axioms formula_sound
#print axioms step
#print axioms bound_of_lrat
end Erdos142WindowClauses
