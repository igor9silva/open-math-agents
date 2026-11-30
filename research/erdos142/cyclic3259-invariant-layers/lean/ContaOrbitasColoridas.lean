import ProgressoesComUmaFibraExtra
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Count occupied multiplicative fibres in a four-term-free three-colour lift. -/
namespace ThreeColourException.FieldProgression
open Finset
variable {K : Type*} [Field K] [DecidableEq K]

def powerTags (n : ℕ) (A : Finset (K×C)) : Finset (K×C) :=
  (A.filter (fun p=>p.1≠0)).image (fun p=>(p.1^n,p.2))

/-- Each nonzero power and colour accounts for at most n positions. At zero
at most two colours are possible because three give a vertical progression. -/
theorem card_le_powerTags {n : ℕ} (hn : 0<n) (A : Finset (K×C))
    (safe : LiftFree (fun x c=>(x,c)∈A)) : A.card ≤ n*(powerTags n A).card+2 := by
  classical
  have hole : ∃ c : C, (0,c)∉A := by
    by_contra! all
    apply safe 0 0 0 1 (Or.inr one_ne_zero)
    simpa only [zero_add,mul_zero] using
      (show (0,(0:C))∈A ∧ (0,(1:C))∈A ∧ (0,(2:C)*1)∈A ∧ (0,(3:C)*1)∈A from
        ⟨all _,all _,all _,all _⟩)
  obtain ⟨empty,absent⟩:=hole
  let vertical := ({(0:K)}:Finset K) ×ˢ (univ.erase empty)
  let fibre (p : K×C) := (Polynomial.nthRoots n p.1).toFinset ×ˢ ({p.2}:Finset C)
  have sub : A ⊆ (powerTags n A).biUnion fibre ∪ vertical := by
    intro p hp
    by_cases zero : p.1=0
    · apply mem_union_right
      apply mem_product.mpr
      refine ⟨mem_singleton.mpr zero,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
      intro h
      have eq : p=((0:K),empty) := Prod.ext zero h
      exact absent (eq ▸ hp)
    · apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨(p.1^n,p.2),mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,zero⟩,rfl⟩,?_⟩
      exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hn).mpr rfl),
        mem_singleton.mpr rfl⟩
  have fibre_bound (p : K×C) : (fibre p).card ≤ n := by
    simp only [fibre,card_product,card_singleton,mul_one]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n _)
  have union_bound : ((powerTags n A).biUnion fibre).card ≤ n*(powerTags n A).card :=
    calc
      _ ≤ ∑ p∈powerTags n A,(fibre p).card := card_biUnion_le
      _ ≤ ∑ _p∈powerTags n A,n := sum_le_sum (fun p _=>fibre_bound p)
      _ = _ := by simp [Nat.mul_comm]
  have vertical_size : vertical.card=2 := by simp [vertical,C,ZMod.card]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (by rw [vertical_size];exact Nat.add_le_add_right union_bound 2))

theorem seven_tags_of_large (A : Finset (K×C)) (safe : LiftFree (fun x c=>(x,c)∈A))
    (large : 1088<A.card) : 7≤(powerTags 181 A).card := by
  have := card_le_powerTags (n:=181) (by decide) A safe
  omega

#print axioms card_le_powerTags
#print axioms seven_tags_of_large
end ThreeColourException.FieldProgression
