import PrefixosDasJanelasCiclicas
import CiclosDeDiferencasCNF

/-! Prefix counts give an assignment to an arbitrary DIMACS formula. Every
accepted clause must be explained by a cyclic progression, by valid count
inequalities, or by the exclusion of a specified set of the target size. -/
namespace Erdos142WindowClauses
open Finset Std.Sat Erdos142CyclicWindowCapacity Erdos142DifferenceClauses

def tallyPrefix (S : Finset ℕ) (i : ℕ) : ℤ := (initialPart S i).card
def site (i : ℕ) : Edge := ⟨i+1,i,-1⟩

theorem prefix_zero (S : Finset ℕ) : tallyPrefix S 0=0 := by simp [tallyPrefix,initialPart]

theorem prefix_full {S : Finset ℕ} {w : ℕ} (fit : S⊆range w) : tallyPrefix S w=S.card := by
  have h : initialPart S w=S := filter_true_of_mem (fun _ hx => mem_range.mp (fit hx))
  simp [tallyPrefix,h]

theorem prefix_succ (S : Finset ℕ) (i : ℕ) :
    tallyPrefix S (i+1)=tallyPrefix S i+(if i∈S then 1 else 0) := by
  have step : initialPart S (i+1)=if i∈S then insert i (initialPart S i) else initialPart S i := by
    ext x
    by_cases h : i∈S
    · simp only [if_pos h,initialPart,mem_filter,mem_insert]
      constructor
      · rintro ⟨hs,lt⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with smaller|equal
        · exact Or.inr ⟨hs,smaller⟩
        · exact Or.inl equal
      · rintro (rfl|⟨hs,lt⟩)
        · exact ⟨h,Nat.lt_succ_self _⟩
        · exact ⟨hs,Nat.lt_succ_of_lt lt⟩
    · simp only [if_neg h,initialPart,mem_filter]
      apply and_congr_right
      intro hs
      have ne : x≠i := fun eq => h (eq ▸ hs)
      omega
  have absent : i∉initialPart S i := by simp [initialPart]
  by_cases hx : i∈S <;> simp [tallyPrefix,step,hx,absent]

theorem site_iff (S : Finset ℕ) (i : ℕ) : (site i).Holds (tallyPrefix S) ↔ i∈S := by
  by_cases h : i∈S <;> simp [site,Edge.Holds,prefix_succ,h]

def base (w k : ℕ) (cap : ℕ → ℕ) (e : Edge) : Bool := decide (
    (e.dst≤e.src ∧ 0≤e.cost) ∨
    (e.src≤e.dst ∧ e.dst≤w ∧ e.dst-e.src<w ∧ (cap (e.dst-e.src):ℤ)≤e.cost) ∨
    (e.src=0 ∧ e.dst=w ∧ (k:ℤ)≤e.cost) ∨
    (e.src=w ∧ e.dst=0 ∧ -(k:ℤ)≤e.cost) ∨
    (e.src=1 ∧ e.dst=0 ∧ -1≤e.cost) ∨
    (e.src=w ∧ e.dst=w-1 ∧ -1≤e.cost))

theorem base_sound {m n k : ℕ} {cap : ℕ → ℕ} {S : Finset ℕ}
    (previous : ∀j<n+1,Bound m j (cap j)) (inside : n+1≤m)
    (fit : S⊆range (n+1)) (safe : Free m S) (size : S.card=k)
    (first : 0∈S) (last : n∈S) (e : Edge) (yes : base (n+1) k cap e=true) :
    e.Holds (tallyPrefix S) := by
  change tallyPrefix S e.dst ≤ tallyPrefix S e.src+e.cost
  rcases of_decide_eq_true yes with ⟨ij,d⟩|⟨ij,_,short,d⟩|⟨s,t,d⟩|⟨s,t,d⟩|⟨s,t,d⟩|⟨s,t,d⟩
  · have sub : initialPart S e.dst⊆initialPart S e.src := by
      intro x hx
      obtain ⟨mem,lt⟩:=mem_filter.mp hx
      exact mem_filter.mpr ⟨mem,lt_of_lt_of_le lt ij⟩
    have cmp : tallyPrefix S e.dst≤tallyPrefix S e.src := by
      unfold tallyPrefix
      exact_mod_cast card_le_card sub
    omega
  · have lim:=prefix_bound ij (previous _ short) S (fit.trans (range_mono inside)) safe
    change (initialPart S e.dst).card≤(initialPart S e.src).card+cap (e.dst-e.src) at lim
    unfold tallyPrefix
    omega
  · rw [s,t,prefix_zero,prefix_full fit,size]
    omega
  · rw [s,t,prefix_zero,prefix_full fit,size]
    omega
  · have one : tallyPrefix S 1=1 := by simpa [prefix_zero, first] using prefix_succ S 0
    rw [s,t,prefix_zero,one]
    omega
  · have step:=prefix_succ S n
    rw [if_pos last] at step
    rw [s,t,Nat.add_sub_cancel]
    omega

def key (w : ℕ) (aux : Array Edge) (i : ℕ) : Edge :=
  if i<w then site i else aux[i-w]?.getD default

private theorem all_neg_sites {S : Finset ℕ} {w : ℕ} {aux : Array Edge} {c : CNF.Clause ℕ}
    (none : c.eval (assignment (key w aux) (tallyPrefix S))=false) {i : ℕ}
    (small : i<w) (mem : (i,false)∈c) : i∈S := by
  have no := List.any_eq_false.mp none (i,false) mem
  simpa [assignment,key,small,site_iff] using no

def progression (m w a d : ℕ) (c : CNF.Clause ℕ) : Bool :=
  decide (a<m ∧ 0<d ∧ d<m) && (List.range 4).all fun j =>
    let i := (a+j*d)%m
    decide (i<w ∧ (i,false)∈c)

theorem progression_sound {m w a d : ℕ} {c : CNF.Clause ℕ} {S : Finset ℕ}
    (aux : Array Edge) (safe : Free m S) (yes : progression m w a d c=true) :
    c.eval (assignment (key w aux) (tallyPrefix S))=true := by
  apply Bool.eq_true_of_not_eq_false
  intro none
  have checked:=yes
  simp only [progression,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
  obtain ⟨⟨am,dp,dm⟩,all⟩:=checked
  apply safe
  refine ⟨a,d,by positivity,by exact_mod_cast am,by exact_mod_cast dp,by exact_mod_cast dm,?_⟩
  intro j hj lim
  have cast : (j.toNat:ℤ)=j := Int.toNat_of_nonneg hj
  have lt : j.toNat<4 := by omega
  have hit:=all j.toNat (List.mem_range.mpr lt)
  refine ⟨(a+j.toNat*d)%m,all_neg_sites none hit.1 hit.2,?_⟩
  change (((a+j.toNat*d)%m:ℕ):ℤ)=_
  push_cast
  rw [cast]

def excluded (w k : ℕ) (D : Finset ℕ) (c : CNF.Clause ℕ) : Bool :=
  decide (k≤D.card ∧ ∀i∈D,i<w ∧ (i,false)∈c)

theorem excluded_sound {w k : ℕ} {D S : Finset ℕ} {c : CNF.Clause ℕ} (aux : Array Edge)
    (sz : S.card=k) (other : S≠D) (yes : excluded w k D c=true) :
    c.eval (assignment (key w aux) (tallyPrefix S))=true := by
  apply Bool.eq_true_of_not_eq_false
  intro none
  obtain ⟨enough,all⟩:=of_decide_eq_true yes
  have sub : D⊆S := fun i hi => all_neg_sites none (all i hi).1 (all i hi).2
  exact other (eq_of_subset_of_card_le sub (sz ▸ enough)).symm

#print axioms base_sound
#print axioms progression_sound
#print axioms excluded_sound
end Erdos142WindowClauses
