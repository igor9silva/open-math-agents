import PolinomiosDePadroes
import Mathlib.Algebra.Field.ZMod

/-! A finite table of certified affine images reduces a polynomial average
to its coefficient sums by orbit. Equal sums on each orbit imply equal
averages for every subset of the finite field. -/
namespace Erdos142Polynomial
open Finset Erdos142AffineMoments Erdos142AffinePatterns
open scoped BigOperators
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 2100000

def points (xs : List ℕ) : Finset K := (xs.map (fun i : ℕ => (i:K))).toFinset

def mark (A : Finset K) (p : K×K) (i : ℕ) := decide (p.1*(i:K)+p.2∈A)

theorem mono_incidence (A : Finset K) (p : K×K) (xs : List ℕ) :
    (if xs.all (mark A p) then (1:ℤ) else 0)=incidence A (points xs) p := by
  have pmem (z : K) : z∈points xs ↔ ∃ i∈xs, (i:K)=z := by
    simp only [points,List.mem_toFinset,List.mem_map]
  have iff : xs.all (mark A p)=true ↔ transform (points xs) p.1 p.2⊆A := by
    simp only [List.all_eq_true,mark,decide_eq_true_eq]
    constructor
    · intro all z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨i,hi,rfl⟩ := (pmem y).mp hy
      exact all i hi
    · intro h i hi
      exact h (mem_image_of_mem _ ((pmem _).mpr ⟨i,hi,rfl⟩))
  simp only [incidence,iff]

def Expr.valid (rep : ℕ→Finset K) (d : ℕ) : Expr→Bool
  | .zero => true
  | .leaf m => decide (m.tag<d ∧ (m.scale:K)≠0 ∧ transform (points m.sites) (m.scale:K) (m.shift:K)=rep m.tag)
  | .plus l r => l.valid rep d && r.valid rep d

def Expr.weightAt (i : ℕ) : Expr→ℤ
  | .zero => 0
  | .leaf m => if i=m.tag then m.weight else 0
  | .plus l r => l.weightAt i + r.weightAt i

theorem by_orbit (A : Finset K) (rep : ℕ→Finset K) (d : ℕ) (e : Expr) (valid : e.valid rep d=true) :
    total (fun p => e.value (mark A p)) =
      ∑ i∈range d, e.weightAt i*total (incidence A (rep i)) := by
  induction e with
  | zero => simp [Expr.value,Expr.weightAt,total]
  | leaf m =>
    obtain ⟨cap,nz,eq⟩ := of_decide_eq_true valid
    have same := same_count A (points m.sites) (m.scale:K) (m.shift:K) nz
    rw [eq] at same
    simp only [Expr.value,mono_incidence,total_scale,Expr.weightAt,ite_mul,zero_mul]
    rw [sum_ite_eq' _ m.tag (fun j => m.weight*total (incidence A (rep j))),if_pos (mem_range.mpr cap),same]
  | plus l r il ir =>
    obtain ⟨fl,fr⟩ := Bool.and_eq_true_iff.mp valid
    simpa only [Expr.value,total_add,Expr.weightAt,add_mul,sum_add_distrib] using congrArg₂ (·+·) (il fl) (ir fr)

theorem same_average (A : Finset K) (rep : ℕ→Finset K) (d : ℕ) (e f : Expr)
    (ve : e.valid rep d=true) (vf : f.valid rep d=true)
    (matchWeights : ∀ i<d,e.weightAt i=f.weightAt i) :
    total (fun p => e.value (mark A p))=total (fun p => f.value (mark A p)) := by
  rw [by_orbit A rep d e ve,by_orbit A rep d f vf]
  apply sum_congr rfl
  intro i hi
  rw [matchWeights i (mem_range.mp hi)]

#print axioms same_average
end Erdos142Polynomial
