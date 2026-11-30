import VarreduraDeLacunas

/-! A certificate lists actual arithmetic progressions. At each one a
candidate set must hit it in some segment. Split at the first segment
whose chosen option hits. Every leaf exhausts a family of domain choices. -/
namespace Erdos142DomainProof
open Finset Erdos142MissingSites Erdos142HoleScan
set_option maxHeartbeats 2200000
set_option maxRecDepth 30000

abbrev Domain := List ℕ
abbrev Family := List Domain
def Selection (xs : List ℕ) (ds : Family) := List.Forall₂ (fun x D => x∈D) xs ds
def meetsMask (z e : ℕ) : Bool := (z &&& e) != 0

def choicesAt (e : ℕ) : Family → List Family
  | [] => []
  | D::ds =>
    let yes := D.filter (fun z => meetsMask z e)
    let no := D.filter (fun z => !(meetsMask z e))
    (if yes.isEmpty then [] else [yes::ds]) ++
    (if no.isEmpty then [] else (choicesAt e ds).map (no::·))

theorem selection_split {xs : List ℕ} {ds : Family} {e : ℕ} (choice : Selection xs ds)
    (met : ∃ z∈xs,meetsMask z e=true) : ∃ alt∈choicesAt e ds,Selection xs alt := by
  induction choice with
  | nil => simp at met
  | @cons x D xs Ds mem tail ih =>
    let yes := D.filter (fun z => meetsMask z e)
    let no := D.filter (fun z => !(meetsMask z e))
    by_cases yes_ : meetsMask x e=true
    · have used : x∈yes := List.mem_filter.mpr ⟨mem,yes_⟩
      have nonempty : yes.isEmpty=false := by cases h : yes with
        | nil => simp [h] at used
        | cons v vs => rfl
      refine ⟨yes::Ds,?_,List.Forall₂.cons used tail⟩
      apply List.mem_append_left _;change _∈if yes.isEmpty then _ else _
      rw [nonempty];simp [yes]
    · obtain ⟨z,zm,b⟩ := met
      have rest : z∈xs := by rcases List.mem_cons.mp zm with rfl|r;exact False.elim (yes_ b);exact r
      obtain ⟨alt,legal,select⟩ := ih ⟨z,rest,b⟩
      have used : x∈no := List.mem_filter.mpr ⟨mem,by simpa using yes_⟩
      have nonempty : no.isEmpty=false := by cases h : no with
        | nil => simp [h] at used
        | cons v vs => rfl
      refine ⟨no::alt,?_,List.Forall₂.cons used select⟩
      apply List.mem_append_right _;change _∈if no.isEmpty then _ else _
      rw [nonempty];exact List.mem_map.mpr ⟨alt,legal,rfl⟩

def admissible (p n : ℕ) (xs : List ℕ) : Prop :=
  ∀ e : ℕ×ℕ,valid p n e → ∃ z∈xs,meetsMask z (edge p e.1 e.2)=true
def survives (p n : ℕ) (ds : Family) : Prop := ∃ xs,Selection xs ds ∧ admissible p n xs

/-- The lowest seventeen bits encode one progression. Its origin is in
the lowest eleven bits. The next token is obtained by shifting right. -/
def check (p n : ℕ) : ℕ → ℕ → List Family → Bool
  | 0,_,jobs => jobs.isEmpty
  | _+1,_,[] => false
  | k+1,data,F::todo =>
    let a := data%2048
    let d := (data/2048)%64
    decide (valid p n (a,d)) && check p n k (data/131072) (choicesAt (edge p a d) F ++ todo)

theorem check_sound {p n k data : ℕ} {jobs : List Family} (ok : check p n k data jobs=true) :
    ∀ ds∈jobs,¬survives p n ds := by
  induction k generalizing data jobs with
  | zero =>
    cases jobs with
    | nil => simp
    | cons F rest => contradiction
  | succ k ih =>
    cases jobs with
    | nil => simp
    | cons F rest =>
      rw [check,Bool.and_eq_true] at ok
      have good := of_decide_eq_true ok.1
      intro ds hds
      rcases List.mem_cons.mp hds with rfl|later
      · rintro ⟨xs,choice,all_⟩
        obtain ⟨alt,into,select⟩ := selection_split choice (all_ _ good)
        exact ih ok.2 alt (List.mem_append_left _ into) ⟨xs,select,all_⟩
      · exact ih ok.2 ds (List.mem_append_right _ later)

def verify (p n : ℕ) (ds : Family) (k data : ℕ) : Bool :=
  check p n k data (if ds.any List.isEmpty then [] else [ds])

theorem domains_inhabited {xs : List ℕ} {ds : Family} (pick : Selection xs ds) :
    ds.any List.isEmpty=false := by
  induction pick with
  | nil => rfl
  | @cons x D xs Ds h tail ih =>
    cases D with
    | nil => simp at h
    | cons b rest => simpa using ih

theorem verify_sound {p n k data : ℕ} {ds : Family} (v : verify p n ds k data=true) : ¬survives p n ds := by
  rintro ⟨xs,pick,all_⟩
  have nonempty := domains_inhabited pick
  unfold verify at v;rw [nonempty] at v
  exact check_sound v ds (by simp) ⟨xs,pick,all_⟩

def siteMask (points : List ℕ) := points.foldr (fun x t => 2^x ||| t) 0

theorem site_bit {v : List ℕ} {x : ℕ} (inside : x∈v) : (siteMask v).testBit x=true := by
  induction v with
  | nil => simp at inside
  | cons y rest ih =>
    change (2^y ||| siteMask rest).testBit x=true
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    rcases List.mem_cons.mp inside with rfl|h
    · exact Or.inl rfl
    · exact Or.inr (ih h)

theorem admissible_of_covered {p n : ℕ} {H : Finset ℕ} {xs : List ℕ}
    (hit : hits p n H) (cover : ∀ x∈H,∃ z∈xs,z.testBit x=true) : admissible p n xs := by
  intro e good
  obtain ⟨i,ip,mem⟩ := hit e good
  obtain ⟨z,in_,bit⟩ := cover _ mem
  refine ⟨z,in_,?_⟩
  have other := on_edge (a:=e.1) (d:=e.2) ip
  change z.testBit (e.1+i*e.2)=true at bit
  apply bne_iff_ne.mpr
  intro eq
  have same := congrArg (fun m : ℕ => m.testBit (e.1+i*e.2)) eq
  simp [Nat.testBit_and,bit,other] at same

#print axioms verify_sound
#print axioms admissible_of_covered
end Erdos142DomainProof
