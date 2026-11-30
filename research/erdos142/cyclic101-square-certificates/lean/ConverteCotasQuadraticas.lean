import FiltroTreze101
import ExemploDosQuadrados25

/-! A bound checked on every normalized quartic slice applies to any set with
the prescribed number of points in the nonzero squares. -/
namespace Erdos142SquareCaps
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterAtlas Erdos142QuarterForest

def IdentifiesWords (l : ℕ) (required : ℕ → ℕ) : Prop :=
  ∀ B : Finset G, Free B → l ≤ (quarter ∩ B).card →
    (∀ r : Fin 25, quarterWord B ≤ rotate25 (quarterWord B) r.val) →
    (required (quarterWord B / 2^18)).testBit (quarterWord B % 2^18) = true

def Pages (m k : ℕ) (required : ℕ → ℕ) : Prop :=
  ∀ p : Fin 128, ∃ guard : Exclusion m k 18 p.val,
    required p.val &&& guard.mask = required p.val

theorem orient_half {k l : ℕ} (split : 2*(l-1) < k) {A : Finset G}
    (safe : Free A) (quota : k ≤ (half ∩ A).card) :
    ∃ B : Finset G, B.card = A.card ∧ Free B ∧ k ≤ (half ∩ B).card ∧ l ≤ (quarter ∩ B).card ∧
      ∀ r : Fin 25, quarterWord B ≤ rotate25 (quarterWord B) r.val := by
  by_cases enough : l ≤ (quarter ∩ A).card
  · exact normalize A rfl safe quota enough
  · have sizes : (half ∩ A).card ≤ (quarter ∩ A).card + (dilate 4 quarter ∩ A).card := by
      rw [half, union_inter_distrib_right]
      exact card_union_le _ _
    have nz : (4 : G) ≠ 0 := by decide
    let B := pull A 4 0 nz
    have q : k ≤ (half ∩ B).card := by
      unfold B
      rwa [overlap_dilate, template_facts.2.2.2.2]
    have h : l ≤ (quarter ∩ B).card := by
      unfold B
      rw [overlap_dilate]
      omega
    exact normalize B (card_map _) (free_pull A safe _ _ _) q h

theorem upper_of_pages {m k l : ℕ} {table : ℕ → ℕ} (split : 2*(l-1) < k+1)
    (entry : IdentifiesWords l table) (coverage : Pages m k table)
    (A : Finset G) (safe : Free A) (many : k+1 ≤ (half ∩ A).card) : A.card ≤ m := by
  obtain ⟨B, sz, sf, q, h, least⟩ := orient_half split safe many
  have bit := entry B sf h least
  have small := word_bounded B
  let p : Fin 128 := ⟨quarterWord B / 2^18, by omega⟩
  obtain ⟨g, certified⟩ := coverage p
  have bound := covered_exclusion g certified B sf rfl bit
  omega

#print axioms orient_half
#print axioms upper_of_pages
end Erdos142SquareCaps
