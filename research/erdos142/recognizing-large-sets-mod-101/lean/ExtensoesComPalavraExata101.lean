import ExtensoesDeUmNucleo101
import RaizDeBlocos101

namespace Erdos142CoreExtensions
open Finset Erdos142Reduction Erdos142Packed Erdos142SquareExamples Erdos142QuarterAtlas
open Erdos142QuarterForest (initial_sound)

theorem quarter_completions {p z cap word : ℕ} {solutions : List ℕ}
    (cert : CompletionList p z cap solutions) (facts : rootFacts word p z) {A : Finset G}
    (safe : Free A) (value : quarterWord A=word) (large : cap<A.card) :
    ∃ w∈solutions,A=decoded w := by
  refine cert A safe ?_ ?_ large
  · intro x hx
    exact of_decide_eq_true (initial_sound A x true (value ▸ (facts x).1 hx))
  · intro x hx
    apply Bool.eq_false_iff.mpr
    intro hz
    exact of_decide_eq_false (initial_sound A x false (value ▸ (facts x).2 hz)) hx

#print axioms quarter_completions
end Erdos142CoreExtensions
