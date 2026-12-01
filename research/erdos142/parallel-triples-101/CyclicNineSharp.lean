import OrbitCounts
import NineProofComplete

/-! Exact fixed-step maximum and structure of all equality cases, with no certificate hypothesis. -/
namespace ParallelTriples.CyclicNine
open Finset ParallelTriples101
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

theorem nine_forces {A : Finset G} (safe : Free A) {s : G} (step : s≠0)
    (many : 9 ≤ (starts A s).card) : A.card=27 ∧ (starts A s).card=9 ∧ ∃ t : G,
      A=nine.image (fun x => t+s*x) ∨ A=nine.image (fun x => t-s*x) :=
  classify_with certified safe step many

theorem at_most_nine {A : Finset G} (safe : Free A) {s : G} (step : s≠0) : (starts A s).card≤9 := by
  by_contra! h
  have eq := (nine_forces safe step (by omega)).2.1
  omega

theorem nine_attained {s : G} (step : s≠0) :
    ∃ A : Finset G, Free A ∧ A.card=27 ∧ (starts A s).card=9 := by
  refine ⟨pull nine s⁻¹ 0,free_pull nine_free (inv_ne_zero step) 0,?_,?_⟩
  · rw [card_pull _ (inv_ne_zero step),nine_statistics.1]
  · rw [starts_pull,inv_mul_cancel₀ step,card_pull _ (inv_ne_zero step),nine_statistics.2.1,nine_statistics.2.2]

theorem equality_shapes {A : Finset G} (safe : Free A) {s : G} (step : s≠0) :
    (starts A s).card=9 ↔ ∃ t : G, A=shape s t ∨ A=shape (-s) t :=
  nine_iff_with certified safe step

#print axioms equality_shapes
#print axioms nine_forces
#print axioms at_most_nine
#print axioms nine_attained
end ParallelTriples.CyclicNine
