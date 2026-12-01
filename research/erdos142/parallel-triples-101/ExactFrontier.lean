import EightNormalization
import CyclicNineSharp

/-! The fixed-step extremal function by cardinality. The packing inequality
gives its first range. The results at nine and eight starts give its drops. -/
namespace ParallelTriples.CyclicEight
open Finset ParallelTriples101 ParallelTriples.CyclicNine
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def maximum (n : ℕ) := if n ≤ 27 then n/3 else if n ≤ 29 then 8 else 7

theorem upper_with (cert : Required 7 0 0) {A : Finset G} (safe : Free A) {s : G}
    (step : s≠0) : (starts A s).card ≤ maximum A.card := by
  by_cases small : A.card ≤ 27
  · rw [maximum,if_pos small]
    have := three_times_starts_le A safe s step
    omega
  by_cases mid : A.card ≤ 29
  · rw [maximum,if_neg small,if_pos mid]
    by_contra! h
    have := (nine_forces safe step (by omega : 9 ≤ (starts A s).card)).1
    omega
  · rw [maximum,if_neg small,if_neg mid]
    by_contra! h
    have := at_most_twenty_nine_with cert safe step (by omega : 8 ≤ (starts A s).card)
    omega

private def smallSet (n : ℕ) : Finset G :=
  (([0,1,2,5,6,7,10,11,12,20,21,22,39,40,41,44,45,46,53,54,55,63,64,65,68,69,70] : List G).take n).toFinset

private theorem prefix_checked : ∀ i : Fin 28, smallSet i.val ⊆ nine ∧
    (smallSet i.val).card=i.val ∧ (starts (smallSet i.val) 1).card=i.val/3 := by decide +kernel

private theorem inherits {A B : Finset G} (h : A⊆B) (safe : Free B) : Free A := by
  intro a d nz hit
  exact safe a d nz ⟨h hit.1,h hit.2.1,h hit.2.2.1,h hit.2.2.2⟩

private theorem achieve_one (n : ℕ) (size : n≤31) :
    ∃ B : Finset G, Free B ∧ B.card=n ∧ (starts B 1).card=maximum n := by
  by_cases small : n≤27
  · obtain ⟨sub,card,count⟩ := prefix_checked ⟨n,by omega⟩
    exact ⟨smallSet n,inherits sub nine_free,card,by simpa [maximum,small] using count⟩
  have largeCases : n=28 ∨ n=29 ∨ n=30 ∨ n=31 := by omega
  rcases largeCases with rfl|rfl|rfl|rfl
  · exact ⟨_,boundary_witnesses 28 8 94555946169132318937579527 (by decide)⟩
  · exact ⟨_,boundary_witnesses 29 8 94555946169132318937580039 (by decide)⟩
  · exact ⟨_,boundary_witnesses 30 7 1861141571676678893330006951 (by decide)⟩
  · exact ⟨_,boundary_witnesses 31 7 1861141571676678893330006967 (by decide)⟩

theorem attained (n : ℕ) (size : n≤31) {s : G} (step : s≠0) :
    ∃ A : Finset G, Free A ∧ A.card=n ∧ (starts A s).card=maximum n := by
  obtain ⟨B,safe,sizeB,count⟩ := achieve_one n size
  refine ⟨pull B s⁻¹ 0,free_pull safe (inv_ne_zero step) 0,?_,?_⟩
  · rw [card_pull _ (inv_ne_zero step),sizeB]
  · rw [starts_pull,inv_mul_cancel₀ step,card_pull _ (inv_ne_zero step),count]

#print axioms upper_with
#print axioms attained
end ParallelTriples.CyclicEight
