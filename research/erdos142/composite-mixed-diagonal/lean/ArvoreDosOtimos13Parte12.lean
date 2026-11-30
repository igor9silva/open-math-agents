import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace ArvoreDosOtimos13Parte12
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_9_10 : ¬possible 15 184 (known 13) (family 15 12 4 9 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 9 10) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_9_11 : ¬possible 15 184 (known 13) (family 15 12 4 9 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 9 11) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_9_12 : ¬possible 15 184 (known 13) (family 15 12 4 9 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 9 12) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_10_10 : ¬possible 15 184 (known 13) (family 15 12 4 10 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 10 10) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_10_11 : ¬possible 15 184 (known 13) (family 15 12 4 10 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 10 11) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_10_12 : ¬possible 15 184 (known 13) (family 15 12 4 10 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 10 12) 0 0x0=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(9,10),(9,11),(9,12),(10,10),(10,11),(10,12)]
theorem checked : ∀ v∈pairs,¬possible 15 184 (known 13) (family 15 12 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_9_10
  · exact case_9_11
  · exact case_9_12
  · exact case_10_10
  · exact case_10_11
  · exact case_10_12

#print axioms checked
end ArvoreDosOtimos13Parte12
