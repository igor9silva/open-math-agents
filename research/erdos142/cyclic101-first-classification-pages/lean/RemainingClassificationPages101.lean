import PrimeirasPaginasDaClassificacao101

/-! The exact global classification follows from coverage of twenty named pages. -/
namespace Erdos142ClassifiedPages
open Finset Erdos142QuarterAtlas Erdos142ClassifiedForest Erdos142AffineNormal
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 3500000

def remainingPages : Finset ℕ :=
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21}

theorem page_partition (p : Fin 128) :
    p.val ∈ remainingPages ∨ p.val = 22 ∨ p.val = 25 ∨ required9 p.val = 0 := by
  obtain ⟨p,hp⟩ := p
  change p ∈ remainingPages ∨ p = 22 ∨ p = 25 ∨ required9 p = 0
  interval_cases p <;> decide +kernel

private theorem cover_union {wanted left right : ℕ} (covered : wanted &&& left = wanted) :
    wanted &&& (left ||| right) = wanted := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun x : ℕ => x.testBit i) covered
  simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
  cases hw : wanted.testBit i <;> cases hl : left.testBit i <;> simp_all

theorem classification_from_twenty (rest : Register 30 17)
    (fills : ∀ p : Fin 128, p.val ∈ remainingPages →
      required9 p.val &&& rest.masks[p.val] = required9 p.val) :
    NormalClassification := by
  apply classification_of_complete (unite firstPages rest)
  unfold complete
  apply decide_eq_true
  intro p
  simp only [unite, Vector.getElem_ofFn]
  rcases page_partition p with pending | a | b | empty
  · rw [Nat.or_comm]
    exact cover_union (fills p pending)
  · exact cover_union (covers_first_pages p (Or.inl a))
  · exact cover_union (covers_first_pages p (Or.inr b))
  · simp [empty]

#print axioms page_partition
#print axioms classification_from_twenty
end Erdos142ClassifiedPages
