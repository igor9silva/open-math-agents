import OpcoesDasFaixas

/-! A short list of pairs (window start, pure block start) covers the
admissible placements of the two marked rows. -/
namespace Erdos142DomainProof

abbrev GoodWindow (p K A a b v u : ℕ) : Prop :=
  v+K≤p-1 ∧ v≤u ∧ u+A≤v+K ∧
  (a<v ∨ v+K≤a ∨ b<v ∨ v+K≤b) ∧
  (a<u ∨ u+A≤a) ∧ (b<u ∨ u+A≤b)

def windowTest (p K A a b : ℕ) (ws : List (ℕ×ℕ)) : Bool :=
  ws.any (fun w => decide (GoodWindow p K A a b w.1 w.2))

theorem choose_window {p K A a b : ℕ} {ws : List (ℕ×ℕ)}
    (yes : windowTest p K A a b ws=true) : ∃ v u,GoodWindow p K A a b v u := by
  obtain ⟨w,_,ok⟩ := List.any_eq_true.mp yes
  exact ⟨w.1,w.2,of_decide_eq_true ok⟩

end Erdos142DomainProof
