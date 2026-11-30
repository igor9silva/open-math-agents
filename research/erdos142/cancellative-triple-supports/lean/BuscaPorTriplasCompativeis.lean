import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Upper bounds for a finite family with forbidden pairs and triples.
Including the first object discards incompatible singletons and turns
each forbidden triple through it into a forbidden pair. -/
namespace Erdos142Packing
open Finset
variable {α : Type*} [DecidableEq α]

def check (triple : α → α → α → Bool) :
    ℕ → (α → α → Bool) → ℕ → List α → Bool
  | 0, _, budget, pool => decide (pool.length ≤ budget)
  | depth + 1, pair, budget, pool =>
    if pool.length ≤ budget then true else
    match budget, pool with
    | allowance + 1, x :: rest =>
      check triple depth pair (allowance+1) rest &&
      check triple depth (fun a b => pair a b && triple x a b) allowance
        (rest.filter (pair x))
    | _, _ => false

theorem pool_bound (F : Finset α) (xs : List α)
    (sub : ∀ a ∈ F, a ∈ xs) : F.card ≤ xs.length :=
  (card_le_card (show F ⊆ xs.toFinset from fun x hx => List.mem_toFinset.mpr (sub x hx))).trans
    (List.toFinset_card_le xs)

theorem check_sound (triple : α → α → α → Bool) (depth : ℕ)
    (pair : α → α → Bool) (budget : ℕ) (xs : List α) (F : Finset α)
    (checked : check triple depth pair budget xs = true)
    (sub : ∀ a ∈ F, a ∈ xs)
    (two : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → pair a b = true)
    (three : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
      a ≠ b → a ≠ c → b ≠ c → triple a b c = true) : F.card ≤ budget := by
  induction depth generalizing pair budget xs F with
  | zero => exact (pool_bound F xs sub).trans (of_decide_eq_true checked)
  | succ h ih =>
    by_cases short : xs.length ≤ budget
    · exact (pool_bound F xs sub).trans short
    cases xs with
    | nil => simp at short
    | cons x rest =>
      cases budget with
      | zero => simp [check] at checked
      | succ k =>
        rw [check, if_neg short, Bool.and_eq_true] at checked
        by_cases selected : x ∈ F
        · have tail : ∀ a ∈ F.erase x, a ∈ rest.filter (pair x) := by
            intro a ha
            obtain ⟨ne,mem⟩ := mem_erase.mp ha
            exact List.mem_filter.mpr ⟨(List.mem_cons.mp (sub a mem)).resolve_left ne,
              two x selected a mem ne.symm⟩
          have feasible : ∀ a ∈ F.erase x, ∀ b ∈ F.erase x, a ≠ b →
              (pair a b && triple x a b) = true := by
            intro a ha b hb ne
            obtain ⟨na,ma⟩ := mem_erase.mp ha
            obtain ⟨nb,mb⟩ := mem_erase.mp hb
            simp [two a ma b mb ne,three x selected a ma b mb na.symm nb.symm ne]
          have smaller := ih _ _ _ _ checked.2 tail feasible
            (fun a ha b hb c hc => three a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc))
          have exactSize := card_erase_add_one selected
          omega
        · apply ih _ _ _ _ checked.1 _ two three
          intro a ha
          exact (List.mem_cons.mp (sub a ha)).resolve_left (fun eq => selected (eq ▸ ha))

#print axioms check_sound
end Erdos142Packing
