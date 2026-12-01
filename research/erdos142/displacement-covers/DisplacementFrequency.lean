import LinearHost

namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- One set in the original interval simultaneously supplies the displayed number
of starts for every requested displacement. -/
theorem frequency (N Q : ℕ) {A : Finset ℕ} (bound : A⊆Icc 1 N) (safe : Free A) :
    ∃ B : Finset ℕ, B⊆Icc 1 N ∧ Free B ∧ ∀ d≤Q, ∃ s∈({1,3,4} : Finset ℕ),
      A.card ≤ (2*(243*Q+10003)+1)*(paired B s d).card+(243*Q+10003) := by
  obtain ⟨D,safeD,w,shifts⟩ := linear_host Q
  obtain ⟨B,T,boundB,freeB,count,copy⟩ := frequent_template D safeD w bound safe
  refine ⟨B,boundB,freeB,?_⟩
  intro d hd
  obtain ⟨s,hs,x,r0,r1⟩ := shifts d hd
  let X := T.image fun t => t+x
  have sub : X⊆paired B s d := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    have first := move (copy t ht) r0
    have second := move (copy t ht) r1
    exact mem_filter.mpr ⟨first.1,first.2.1,first.2.2,by simpa [Nat.add_assoc] using second.1,
      by simpa [Nat.add_assoc] using second.2.1,by simpa [Nat.add_assoc] using second.2.2⟩
  have cap := card_le_card sub
  have eq : X.card=T.card := card_image_of_injective _ fun _ _ e => Nat.add_right_cancel e
  rw [eq] at cap
  exact ⟨s,hs,count.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)⟩
where
  move {D B : Finset ℕ} {a s x : ℕ} (h : ∀ j∈D,a+j∈B) (r : row D s x) : row B s (a+x) :=
    ⟨h _ r.1,by simpa [Nat.add_assoc] using h _ r.2.1,by simpa [Nat.add_assoc] using h _ r.2.2⟩

/-- At separation three, every common step from one through three forces four. -/
theorem three_obstruction {D : Finset ℕ} (safe : Free D) {s x : ℕ}
    (pos : 0<s) (small : s≤3) (r : row D s x) (t : row D s (x+3)) : False := by
  obtain ⟨a,b,c⟩ := r
  obtain ⟨e,f,g⟩ := t
  have cases : s=1 ∨ s=2 ∨ s=3 := by omega
  rcases cases with rfl|rfl|rfl
  · exact safe x 1 (by decide) ⟨a,b,c,e⟩
  · apply safe (x+2) 1 (by decide)
    exact ⟨b,by convert e using 1 <;> omega,by convert c using 1 <;> omega,by convert f using 1 <;> omega⟩
  · exact safe x 3 (by decide) ⟨a,b,c,by convert g using 1 <;> omega⟩

#print axioms frequency
#print axioms three_obstruction
end ParallelTriples.Patterns
