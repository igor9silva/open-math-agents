import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos19Parte8
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_11_13 : ¬possible 21 382 (known 19) (family 21 18 4 11 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 11 13) 3 0x235031723868=true) ⟨xs,choices,ad⟩

private theorem case_11_14 : ¬possible 21 382 (known 19) (family 21 18 4 11 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 11 14) 3 0x235031723868=true) ⟨xs,choices,ad⟩

private theorem case_11_15 : ¬possible 21 382 (known 19) (family 21 18 4 11 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 11 15) 3 0x235870d0600e=true) ⟨xs,choices,ad⟩

private theorem case_11_16 : ¬possible 21 382 (known 19) (family 21 18 4 11 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 11 16) 3 0x235870d0600e=true) ⟨xs,choices,ad⟩

private theorem case_11_17 : ¬possible 21 382 (known 19) (family 21 18 4 11 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 11 17) 3 0x235870d0600e=true) ⟨xs,choices,ad⟩

private theorem case_11_18 : ¬possible 21 382 (known 19) (family 21 18 4 11 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 11 18) 3 0x1a00870d0600e=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(11,13),(11,14),(11,15),(11,16),(11,17),(11,18)]
theorem checked : ∀ v∈pairs,¬possible 21 382 (known 19) (family 21 18 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_11_13
  · exact case_11_14
  · exact case_11_15
  · exact case_11_16
  · exact case_11_17
  · exact case_11_18

#print axioms checked
end CortesCompactosDosOtimos19Parte8
