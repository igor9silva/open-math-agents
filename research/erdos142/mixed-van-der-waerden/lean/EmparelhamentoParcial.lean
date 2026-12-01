import Mathlib

/-! A maximal partial assignment of distinct columns leaves an empty bipartite
rectangle between the unmatched inputs and unused columns. -/
namespace Erdos142PartialMatching
open Finset
set_option maxHeartbeats 1300000

theorem partial_assignment (U B : Finset ℕ) (edge : ℕ → ℕ → Prop) :
    ∃ S : Finset ℕ,∃ f : ℕ → ℕ,S ⊆ U ∧ Set.InjOn f (S:Set ℕ) ∧
      (∀ u∈S,f u∈B ∧ edge u (f u)) ∧
      ∀ u∈U\S,∀ b∈B\S.image f,¬edge u b := by
  classical
  let eligible (T : Finset ℕ) := ∃ g : ℕ → ℕ,Set.InjOn g (T:Set ℕ) ∧ ∀ u∈T,g u∈B ∧ edge u (g u)
  let family := U.powerset.filter eligible
  have zero : ∅ ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun x => 0,by simp,by simp⟩
  obtain ⟨S,good,best⟩ := exists_max_image family card ⟨∅,zero⟩
  obtain ⟨included,valid⟩ := mem_filter.mp good
  obtain ⟨f,inj,chosen⟩ := valid
  have sub := mem_powerset.mp included
  refine ⟨S,f,sub,inj,chosen,?_⟩
  intro u hu b hb candidate
  obtain ⟨uU,uS⟩ := mem_sdiff.mp hu
  obtain ⟨bB,bf⟩ := mem_sdiff.mp hb
  let g (x : ℕ) := if x=u then b else f x
  have old (z : ℕ) (hz : z∈S) : g z=f z := by
    have ne : z≠u := fun e => uS (e ▸ hz)
    simp [g,ne]
  have fresh : g u=b := by simp [g]
  have distinct : Set.InjOn g (insert u S : Finset ℕ) := by
    intro x hx y hy eq
    rcases mem_insert.mp hx with ex|ox <;> rcases mem_insert.mp hy with ey|oy
    · exact ex.trans ey.symm
    · subst x
      rw [fresh,old y oy] at eq
      exact False.elim (bf (mem_image.mpr ⟨y,oy,eq.symm⟩))
    · subst y
      rw [fresh,old x ox] at eq
      exact False.elim (bf (mem_image.mpr ⟨x,ox,eq⟩))
    · rw [old x ox,old y oy] at eq
      exact inj ox oy eq
  have inside : insert u S∈family := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset uU sub),g,distinct,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|ox
    · simpa only [fresh] using And.intro bB candidate
    · simpa only [old x ox] using chosen x ox
  have bigger := best _ inside
  rw [card_insert_of_notMem uS] at bigger
  omega

#print axioms partial_assignment
end Erdos142PartialMatching
