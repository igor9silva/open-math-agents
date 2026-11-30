import SextasPotencias3259

/-! Identify the checked low digit set with an affine image of all sixth powers,
including zero, and identify its two-copy lift. -/
namespace SixthPowerDigits
open Erdos142CyclicWords
set_option maxRecDepth 500000
set_option maxHeartbeats 0

def residue (x : ℕ) := (3*x^6+400)%3259

def powerWord : ℕ → ℕ
  | 0 => 0
  | n+1 => powerWord n ||| 2^(residue n)

theorem bit_iff (n j : ℕ) :
    (powerWord n).testBit j = true ↔ ∃ x<n, residue x = j := by
  induction n with
  | zero => simp [powerWord]
  | succ n ih =>
    rw [powerWord,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true_iff,ih,decide_eq_true_eq]
    constructor
    · rintro (⟨x,hx,h⟩ | h)
      · exact ⟨x,Nat.lt_succ_of_lt hx,h⟩
      · exact ⟨n,Nat.lt_succ_self n,h⟩
    · rintro ⟨x,hx,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt | rfl
      · exact Or.inl ⟨x,hlt,h⟩
      · exact Or.inr h

theorem exact_word : powerWord 3259 = SextasPotencias3259.word := by decide +kernel

private theorem fits : ∀ x ∈ Finset.range 3259, residue x < 3206 := by decide +kernel

theorem low_eq_image : SextasPotencias3259.S = (Finset.range 3259).image residue := by
  ext j
  simp only [SextasPotencias3259.S,digits,Finset.mem_filter,Finset.mem_range,
    ←exact_word,bit_iff,Finset.mem_image]
  constructor
  · exact And.right
  · rintro ⟨x,hx,rfl⟩
    exact ⟨fits x (Finset.mem_range.mpr hx),x,hx,rfl⟩

#print axioms low_eq_image
end SixthPowerDigits
