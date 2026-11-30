import MetadeDensaModulo101

/-! Identify the enumerated field templates with their arithmetic definitions. -/
namespace Erdos142DenseHalves
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 60000

def nonzeroPowers (n : ℕ) : Finset K := (univ.erase (0:K)).image (fun x => x^n)

theorem power_templates : half=nonzeroPowers 2 ∧ quarter=nonzeroPowers 4 ∧
    other=univ.erase (0:K) \ half ∧ dilate (-1) half=half ∧ dilate (-1) other=other := by
  decide +kernel

theorem mem_fourth (a : K) : a∈quarter ↔ ∃ y : K,y≠0 ∧ y^4=a := by
  rw [power_templates.2.1]
  simp [nonzeroPowers]

theorem mem_square (a : K) : a∈half ↔ ∃ y : K,y≠0 ∧ y^2=a := by
  rw [power_templates.1]
  simp [nonzeroPowers]

#print axioms power_templates
end Erdos142DenseHalves
