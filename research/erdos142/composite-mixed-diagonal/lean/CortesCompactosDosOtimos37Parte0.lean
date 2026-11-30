import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos37Parte0
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_10_23 : ¬possible 39 1408 (known 37) (family 39 36 4 10 23) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 39 1408 (family 39 36 4 10 23) 5 0x9759008c804816d80b98=true) ⟨xs,choices,ad⟩

private theorem case_11_23 : ¬possible 39 1408 (known 37) (family 39 36 4 11 23) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 39 1408 (family 39 36 4 11 23) 5 0x1201190094804c16dc0b98=true) ⟨xs,choices,ad⟩

private theorem case_11_24 : ¬possible 39 1408 (known 37) (family 39 36 4 11 24) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 39 1408 (family 39 36 4 11 24) 5 0xbbc90094804c133409c4=true) ⟨xs,choices,ad⟩

private theorem case_12_23 : ¬possible 39 1408 (known 37) (family 39 36 4 12 23) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 39 1408 (family 39 36 4 12 23) 7 0x27b816db2012900982dc0137e0b98=true) ⟨xs,choices,ad⟩

private theorem case_12_24 : ¬possible 39 1408 (known 37) (family 39 36 4 12 24) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 39 1408 (family 39 36 4 12 24) 5 0xbbc90094804c13d209bf=true) ⟨xs,choices,ad⟩

private theorem case_12_25 : ¬possible 39 1408 (known 37) (family 39 36 4 12 25) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 39 1408 (family 39 36 4 12 25) 5 0x12014900b4804c13d609bf=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(10,23),(11,23),(11,24),(12,23),(12,24),(12,25)]
theorem checked : ∀ v∈pairs,¬possible 39 1408 (known 37) (family 39 36 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_10_23
  · exact case_11_23
  · exact case_11_24
  · exact case_12_23
  · exact case_12_24
  · exact case_12_25

#print axioms checked
end CortesCompactosDosOtimos37Parte0
