import ConverteCotasQuadraticas

namespace Erdos142SquareCaps
open Finset Erdos142Reduction Erdos142DenseHalves Erdos142QuarterForest Erdos142Streaming

theorem pages_of_ledger {m k : ℕ} {table : ℕ → ℕ} (acc : Ledger m k)
    (passed : covers acc table = true) : Pages m k table :=
  fun p => ⟨⟨acc.masks[p.val], acc.holds p⟩, coverageAt passed p⟩

theorem verified_quota {m k l : ℕ} {table : ℕ → ℕ} (acc : Ledger m k)
    (passed : covers acc table = true) (split : 2*(l-1) < k+1) (words : IdentifiesWords l table)
    (A : Finset G) (safe : Free A) (many : k+1 ≤ (half ∩ A).card) : A.card ≤ m :=
  upper_of_pages split words (pages_of_ledger acc passed) A safe many

#print axioms verified_quota
end Erdos142SquareCaps
