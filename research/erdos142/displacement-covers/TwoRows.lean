import Mathlib

/-! The exact positive-integer displacements of two parallel triples that force a four-term progression. -/
namespace ParallelTriples.TwoRows
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def occupied (s d x : ℕ) : Prop :=
  x = 0 ∨ x = s ∨ x = 2*s ∨ x = d ∨ x = d+s ∨ x = d+2*s

def resonant (s d : ℕ) : Prop :=
  d = s ∨ d = 2*s ∨ d = 3*s ∨ d = 4*s ∨ 2*d = s ∨ 2*d = 3*s

theorem four_iff (s d : ℕ) (hs : 0 < s) :
    (∃ a h : ℕ, 0 < h ∧ occupied s d a ∧ occupied s d (a+h) ∧
      occupied s d (a+2*h) ∧ occupied s d (a+3*h)) ↔ resonant s d := by
  constructor
  · rintro ⟨a,h,hh,h₀,h₁,h₂,h₃⟩
    unfold occupied at h₀ h₁ h₂ h₃
    unfold resonant
    omega
  · rintro (e|e|e|e|e|e)
    · exact ⟨0,s,hs,by unfold occupied; omega⟩
    · exact ⟨0,s,hs,by unfold occupied; omega⟩
    · exact ⟨0,s,hs,by unfold occupied; omega⟩
    · exact ⟨0,2*s,by omega,by unfold occupied; omega⟩
    · exact ⟨0,d,by omega,by unfold occupied; omega⟩
    · exact ⟨s,d-s,by omega,by unfold occupied; omega⟩

#print axioms four_iff
end ParallelTriples.TwoRows
