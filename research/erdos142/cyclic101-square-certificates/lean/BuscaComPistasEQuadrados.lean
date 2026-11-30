import DezesseisModelosDeOnzePontos
import ExtensoesComPalavraExata101
import PartesDeBlocos101

/-! A node can close by either size bound, or by containing a certified affine
clue. The two size bounds apply to the whole field and the nonzero squares. -/
namespace Erdos142ClueSearch
open Finset Erdos142Reduction Erdos142QuarterAtlas Erdos142DenseHalves
open Erdos142Packed Erdos142SquareExamples
open Erdos142ParallelColors (Cases)
open Erdos142ElevenTemplates (Placement template completion)
open Erdos142QuarterForest (initial_sound)

set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

def Branch (p z quota : ℕ) (result : Finset G) : Prop :=
  ∀ A : Finset G, Free A →
    (∀ x : G, p.testBit x.val = true → x ∈ A) →
    (∀ x ∈ A, z.testBit (x:G).val = false) →
    31 ≤ A.card → quota ≤ (half ∩ A).card → A = result

theorem absent_branch {p z k mode : ℕ} {c : Cases} {t : Layout} {g q : Sheet}
    (paths : layout c p z = t) (flat : spin t.rows mode 1 = mode)
    (whole : sheetChecks t.rows t.present t.absent mode 30 g)
    (square : sheetChecks t.rows t.present t.absent (squareScope t.rows mode) k q)
    (result : Finset G) : Branch p z (k+1) result := by
  intro A sf yes no large many
  obtain ⟨j, hj, ok⟩ := layout_pick c p z A yes no
  rw [paths] at hj ok
  have small := two_caps hj ok.1 ok.2 sf flat whole square
  omega

theorem present_clue {p z k : ℕ} (a : Placement) (nz : a.2.1 ≠ 0)
    (inside : template a ⊆ decoded p) : Branch p z k (completion a) := by
  intro A sf yes _ large _
  have placed : a ∈ Erdos142ElevenTemplates.positions := by
    simpa [Erdos142ElevenTemplates.positions] using nz
  apply Erdos142ElevenTemplates.decoded_by_containment (p := a) (A := A) placed sf large
  intro x hx
  exact yes x (by simpa [decoded] using inside hx)

theorem fork {p z k : ℕ} {outcome : Finset G} (x : G)
    (yes : Branch (p ||| 2^x.val) z k outcome)
    (no : Branch p (z ||| 2^x.val) k outcome) : Branch p z k outcome := by
  intro A safe chosen denied large many
  by_cases hx : x∈A
  · apply yes A safe _ denied large many
    intro y hit
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hit
    rcases hit with h|e
    · exact chosen y h
    · exact (ZMod.val_injective 101 e) ▸ hx
  · apply no A safe chosen _ large many
    intro y hy
    have ne : x.val ≠ y.val := fun h => hx ((ZMod.val_injective 101 h).symm ▸ hy)
    simp [Nat.testBit_or, ne, denied y hy]

theorem exact_word {p z k word : ℕ} {outcome : Finset G} (cert : Branch p z k outcome)
    (facts : rootFacts word p z) {A : Finset G} (safe : Free A)
    (value : quarterWord A = word) (large : 31 ≤ A.card) (many : k ≤ (half ∩ A).card) : A = outcome := by
  refine cert A safe ?_ ?_ large many
  · intro x hx
    exact of_decide_eq_true (initial_sound A x true (value ▸ (facts x).1 hx))
  · intro x hx
    apply Bool.eq_false_iff.mpr
    intro hz
    exact of_decide_eq_false (initial_sound A x false (value ▸ (facts x).2 hz)) hx

#print axioms absent_branch
#print axioms present_clue
#print axioms fork
#print axioms exact_word
end Erdos142ClueSearch
