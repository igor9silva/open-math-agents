import ArvoreDeProgressoes

/-! A separation tree may also use the complement of a proposed optimum.
A hypothetical set outside all listed candidates must meet each such
complement, so the additional branch rule preserves every counterexample. -/
namespace Erdos142OptimizerSearch
open Finset Erdos142DomainProof Erdos142HoleScan Erdos142MissingSites
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

def outsideMask (n : ℕ) (ls : List ℕ) := (2^(n+1)-1) ^^^ siteMask ls

theorem bit_sites {ls : List ℕ} {x : ℕ} : (siteMask ls).testBit x=true ↔ x∈ls := by
  induction ls with
  | nil => simp [siteMask]
  | cons y l ih =>
    change (2^y ||| siteMask l).testBit x=true ↔ x∈y::l
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,List.mem_cons,ih]
    tauto

theorem outside_bit {x n : ℕ} {ls : List ℕ} (bound : x≤n) (away : x∉ls) :
    (outsideMask n ls).testBit x=true := by
  have no : (siteMask ls).testBit x=false := by
    cases yes : (siteMask ls).testBit x
    · rfl
    · exact (away (bit_sites.mp yes)).elim
  simp [outsideMask,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,no,show x<n+1 by omega]

def separates (k n : ℕ) (known : List (List ℕ)) (xs : List ℕ) := admissible k n xs ∧
    ∀ ls∈known,∃ z∈xs,meetsMask z (outsideMask n ls)=true

def possible (k n : ℕ) (known : List (List ℕ)) (F : Family) : Prop :=
    ∃ xs,Selection xs F ∧ separates k n known xs

theorem separates_of_bad {k n : ℕ} {H : Finset ℕ} {xs : List ℕ} {known : List (List ℕ)}
    (fit : H⊆Icc 1 n) (hit : hits k n H) (cover : ∀ x∈H,∃ z∈xs,z.testBit x=true)
    (bad : ∀ ls∈known,¬H⊆ls.toFinset) : separates k n known xs := by
  refine ⟨admissible_of_covered hit cover,?_⟩
  intro ls member
  obtain ⟨x,hx,away⟩:=Finset.not_subset.mp (bad _ member)
  obtain ⟨z,chosen,bit⟩:=cover _ hx
  have other:=outside_bit (ls:=ls) (mem_Icc.mp (fit hx)).2 (by simpa using away)
  refine ⟨z,chosen,bne_iff_ne.mpr ?_⟩
  intro zero
  have eq:=congrArg (fun t:ℕ => t.testBit x) zero
  simp [Nat.testBit_and,bit,other] at eq

def tokenMask (k n : ℕ) (known : List (List ℕ)) (a d : ℕ) : Option ℕ :=
  if d=0 then known[a]?.map (outsideMask n)
  else if valid k n (a,d) then some (edge k a d) else none

theorem met_token {k n a d e : ℕ} {known : List (List ℕ)} {xs : List ℕ}
    (ad : separates k n known xs) (hit : tokenMask k n known a d=some e) :
    ∃ z∈xs,meetsMask z e=true := by
  unfold tokenMask at hit
  split at hit
  · cases get : known[a]? with
    | none => simp [get] at hit
    | some l =>
      simp only [get,Option.map_some,Option.some.injEq] at hit
      rw [←hit]
      exact ad.2 l (List.mem_of_getElem? get)
  · split at hit
    · rename_i ok
      exact (Option.some.inj hit) ▸ ad.1 (a,d) ok
    · contradiction

def checkPlus (k n : ℕ) (known : List (List ℕ)) : ℕ → ℕ → List Family → Bool
  | 0,_,jobs => jobs.isEmpty
  | _+1,_,[] => false
  | f+1,data,F::todo =>
    match tokenMask k n known (data%2048) ((data/2048)%64) with
    | none => false
    | some e => checkPlus k n known f (data/131072) (choicesAt e F ++ todo)

theorem checkPlus_sound {k n f data : ℕ} {known : List (List ℕ)} {jobs : List Family}
    (ok : checkPlus k n known f data jobs=true) : ∀ F∈jobs,¬possible k n known F := by
  induction f generalizing data jobs with
  | zero =>
    cases jobs with
    | nil => simp
    | cons F rest => contradiction
  | succ f ih =>
    cases jobs with
    | nil => simp
    | cons F rest =>
      cases step : tokenMask k n known (data%2048) ((data/2048)%64) with
      | none => simp [checkPlus,step] at ok
      | some e =>
        simp only [checkPlus,step] at ok
        intro G where_
        rcases List.mem_cons.mp where_ with rfl|tail
        · rintro ⟨xs,choice,ad⟩
          obtain ⟨alt,member,select⟩:=selection_split choice (met_token ad step)
          exact ih ok alt (List.mem_append_left _ member) ⟨xs,select,ad⟩
        · exact ih ok G (List.mem_append_right _ tail)

def verifyPlus (k n : ℕ) (known : List (List ℕ)) (F : Family) (f data : ℕ) : Bool :=
  checkPlus k n known f data (if F.any List.isEmpty then [] else [F])

theorem verifyPlus_sound {k n f data : ℕ} {known : List (List ℕ)} {F : Family}
    (ok : verifyPlus k n known F f data=true) : ¬possible k n known F := by
  rintro ⟨xs,choice,ad⟩
  have nonempty:=domains_inhabited choice
  unfold verifyPlus at ok;rw [nonempty] at ok
  exact checkPlus_sound ok F (by simp) ⟨xs,choice,ad⟩

#print axioms separates_of_bad
#print axioms verifyPlus_sound
end Erdos142OptimizerSearch
