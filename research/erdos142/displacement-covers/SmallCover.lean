import DisplacementFrequency

namespace ParallelTriples.Patterns
open Finset ParallelTriples.Comparison
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def example42 : Finset ℕ := {0,1,3,4,6,7,8,11,17,19,20,22,23,25,32,35,36,38,39,42}

theorem example42_free : Free example42 := by
  have short : ∀ i∈example42,i≤42 := by decide +kernel
  have check : ∀ x h : Fin 43, 0<h.val → ¬(x.val∈example42 ∧ x.val+h.val∈example42 ∧
      x.val+2*h.val∈example42 ∧ x.val+3*h.val∈example42) := by decide +kernel
  intro x h pos hits
  have p := short _ hits.2.2.2
  exact check ⟨x,by omega⟩ ⟨h,by omega⟩ pos hits

theorem example42_covers : ∀ d : Fin 5, d.val>0 →
    ∃ s : Fin 5, s.val∈({1,3,4} : Finset ℕ) ∧ ∃ x : Fin 43,
    row example42 s.val x.val ∧ row example42 s.val (x.val+d.val) := by
  unfold row; decide +kernel

#print axioms example42_free
#print axioms example42_covers
end ParallelTriples.Patterns
