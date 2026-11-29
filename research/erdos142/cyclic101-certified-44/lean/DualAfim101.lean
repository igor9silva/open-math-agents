import JanelasSegundoMomento

/-! Exact affine averages of signed quadratic functions of a local occupancy
pattern. A nonnegative local polynomial gives a finite-field upper bound when
its theoretical sum at a proposed cardinality is negative. -/
namespace Erdos142AffineDual
open Finset Erdos142AffineMoments
open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 1200000

abbrev One (K : Type*) := K × ℤ
abbrev Two (K : Type*) := (K × K) × ℤ

def lin (xs : List (One K)) (f : K → ℤ) := (xs.map (fun t => t.2*f t.1)).sum

def quad (xs : List (Two K)) (f : K → ℤ) :=
  (xs.map (fun t => t.2*(f t.1.1*f t.1.2))).sum

def energy (c : ℤ) (s : List (One K)) (t : List (Two K)) (f : K → ℤ) :=
  c + lin s f + quad t f

def signs (A : Finset K) (p : K × K) (i : K) := load A {i} p

omit [Fintype K] in
theorem signs_eq (A : Finset K) (p : K × K) (i : K) :
    signs A p i=if p.1*i+p.2∈A then 1 else 0 := by
  rw [signs,load_count]
  by_cases h : p.1*i+p.2∈A
  · rw [Finset.filter_true_of_mem (by simpa using h)]
    simp [h]
  · simp [h]

private theorem sum_lin (A : Finset K) (s : List (One K)) :
    total (fun p => lin s (signs A p))=
      ((Fintype.card K : ℤ)-1)*A.card*(s.map Prod.snd).sum := by
  induction s with
  | nil => simp [lin,total]
  | cons a s ih =>
    obtain ⟨i,w⟩ := a
    change total (fun p => w*load A {i} p + lin s (signs A p))=_
    rw [total_add,total_scale,first,ih]
    simp only [card_singleton,Nat.cast_one,List.map_cons,List.sum_cons]
    ring

private theorem sum_quad (A : Finset K) (s : List (Two K))
    (off : ∀ t∈s, t.1.1≠t.1.2) :
    total (fun p => quad s (signs A p))=
      (A.card : ℤ)*(A.card-1 : ℤ)*(s.map Prod.snd).sum := by
  induction s with
  | nil => simp [quad,total]
  | cons a s ih =>
    obtain ⟨⟨i,j⟩,w⟩ := a
    have ne : i≠j := off ((i,j),w) (List.mem_cons_self)
    have sep : Disjoint ({i} : Finset K) {j} := by simpa using ne
    change total (fun p => w*(load A {i} p*load A {j} p) + quad s (signs A p))=_
    rw [total_add,total_scale,mixed A _ _ sep,ih (fun t h => off t (List.mem_cons_of_mem _ h))]
    simp only [card_singleton,Nat.cast_one,List.map_cons,List.sum_cons]
    ring

/-- A checkable quadratic separation certificate for an arbitrary finite field.
The sum has exactly one contribution per invertible affine map. -/
theorem dual (A : Finset K) (c : ℤ) (s : List (One K)) (t : List (Two K))
    (off : ∀ p∈t, p.1.1≠p.1.2)
    (local_nonneg : ∀ u v : K, u≠0 → 0≤energy c s t (signs A (u,v))) :
    0 ≤ (Fintype.card K : ℤ)*(Fintype.card K-1 : ℤ)*c +
      ((Fintype.card K : ℤ)-1)*A.card*(s.map Prod.snd).sum +
      (A.card : ℤ)*(A.card-1 : ℤ)*(t.map Prod.snd).sum := by
  have ave : 0≤total (fun p => energy c s t (signs A p)) :=
    sum_nonneg fun u hu => sum_nonneg fun v _ => local_nonneg u v (mem_erase.mp hu).1
  simpa only [energy,total_add,total_const,sum_lin,sum_quad A t off] using ave

#print axioms dual
end Erdos142AffineDual
