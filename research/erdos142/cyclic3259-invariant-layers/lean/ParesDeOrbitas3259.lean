import DadosDosPares3259
import ProgressoesComUmaFibraExtra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! Obstructions linking three order-181-invariant layers of a four-term-free set.
The finite table is a separate input to the structural implication. -/
namespace Erdos142OrbitPairs
open Finset ThreeColourException ThreeColourException.FieldProgression
set_option maxHeartbeats 1600000
set_option maxRecDepth 60000
private instance : Fact (Nat.Prime 3259) := ⟨by decide +kernel⟩

def label (i : ℕ) : F := labels[i]?.getD 0
def orbitLabels : Finset F := ((List.range 18).map label).toFinset

private theorem labelFacts : orbitLabels.card=18 ∧
    (List.range 18).all (fun i => decide (label i^18=1))=true := by decide +kernel

/-- The explicit eighteen labels exhaust the power tags by the polynomial root bound. -/
theorem index_of_power {x : F} (nz : x≠0) : ∃ i : ℕ, i<18 ∧ x^181=label i := by
  let roots := (Polynomial.nthRoots 18 (1:F)).toFinset
  have small : roots.card≤18 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 18 _)
  have sub : orbitLabels ⊆ roots := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (by decide : 0<18)).mpr
      (of_decide_eq_true (List.all_eq_true.mp labelFacts.2 i hi)))
  have same : orbitLabels=roots := eq_of_subset_of_card_le sub (by simpa only [labelFacts.1] using small)
  have hit : x^181∈roots := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_nthRoots (by decide : 0<18)).mpr
    rw [←pow_mul]
    exact ZMod.pow_card_sub_one_eq_one nz
  rw [←same] at hit
  obtain ⟨i,hi,h⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
  exact ⟨i,List.mem_range.mp hi,h.symm⟩

def Good (i j : ℕ) : Prop := label i^3=1 ∧ label j^3=1 ∧ label i≠label j

def Site (i j : ℕ) (z : F) (c : C) : Prop :=
  if c=0 then z^543=1 else if c=1 then z^181=label i else z^181=label j

instance (i j : ℕ) : Decidable (Good i j) := by unfold Good; infer_instance
instance (i j : ℕ) (z : F) (c : C) : Decidable (Site i j z c) := by
  unfold Site
  split
  · infer_instance
  · split <;> infer_instance

def Run (i j w : ℕ) : Prop :=
  let c : C := ((w/3259/3259 : ℕ) : C)
  let a : F := ((w/3259%3259 : ℕ) : F)
  let d : F := ((w%3259 : ℕ) : F)
  Site i j a c ∧ Site i j (a+d) (c+1) ∧
    Site i j (a+2*d) (c+2*1) ∧ Site i j (a+3*d) (c+3*1)
instance (i j w : ℕ) : Decidable (Run i j w) := by unfold Run; infer_instance

def entry (i j : ℕ) : ℕ := witnesses[18*i+j]?.getD 0
def rowCheck (i : ℕ) : Bool := (List.range 18).all fun j => decide (Good i j ∨ Run i j (entry i j))
def certificate := (List.range 18).all rowCheck

def Invariant (S : F → C → Prop) : Prop :=
  ∀ c x y, S x c → y^181=x^181 → S y c

private theorem colors : ∀ c : C, c=0 ∨ c=1 ∨ c=2 := by decide +kernel

theorem pair_of_certificate (checked : certificate=true) {S : F → C → Prop}
    (inv : Invariant S) (safe : LiftFree S) (base : ∀ z : F,z^543=1 → S z 0)
    {x y : F} (nx : x≠0) (ny : y≠0) (left : S x 1) (right : S y 2) :
    x^543=1 ∧ y^543=1 ∧ x^181≠y^181 := by
  obtain ⟨i,hi,xi⟩ := index_of_power nx
  obtain ⟨j,hj,yj⟩ := index_of_power ny
  have h := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp checked i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
  rcases h with good | bad
  · simpa only [Good,show 543=181*3 by decide,pow_mul,xi,yj] using good
  have contained (z : F) (c : C) (atSite : Site i j z c) : S z c := by
    rcases colors c with rfl | rfl | rfl
    · exact base z (by simpa [Site] using atSite)
    · apply inv 1 x z left
      rw [xi]
      simpa [Site,show (1:C)≠0 by decide] using atSite
    · apply inv 2 y z right
      rw [yj]
      simpa [Site,show (2:C)≠0 by decide,show (2:C)≠1 by decide] using atSite
  let w:=entry i j
  let c:C:=((w/3259/3259:ℕ):C)
  let a:F:=((w/3259%3259:ℕ):F)
  let d:F:=((w%3259:ℕ):F)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := bad
  exact False.elim (safe a d c 1 (Or.inr one_ne_zero)
    ⟨contained _ _ h₀,contained _ _ h₁,contained _ _ h₂,contained _ _ h₃⟩)

#print axioms index_of_power
#print axioms pair_of_certificate
end Erdos142OrbitPairs
