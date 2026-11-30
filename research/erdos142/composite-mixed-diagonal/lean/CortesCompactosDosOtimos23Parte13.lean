import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte13
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_13_17 : ¬possible 25 554 (known 23) (family 25 22 4 13 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 13 17) 3 0x6438b0a428d6=true) ⟨xs,choices,ad⟩

private theorem case_13_18 : ¬possible 25 554 (known 23) (family 25 22 4 13 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 13 18) 3 0x6438b0a428d6=true) ⟨xs,choices,ad⟩

private theorem case_13_19 : ¬possible 25 554 (known 23) (family 25 22 4 13 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 13 19) 3 0x6438a0e47010=true) ⟨xs,choices,ad⟩

private theorem case_13_20 : ¬possible 25 554 (known 23) (family 25 22 4 13 20) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 13 20) 3 0x6438a0e47010=true) ⟨xs,choices,ad⟩

private theorem case_13_21 : ¬possible 25 554 (known 23) (family 25 22 4 13 21) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 13 21) 3 0x6438a0e47010=true) ⟨xs,choices,ad⟩

private theorem case_13_22 : ¬possible 25 554 (known 23) (family 25 22 4 13 22) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 13 22) 3 0xa3a8d0667010=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(13,17),(13,18),(13,19),(13,20),(13,21),(13,22)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_13_17
  · exact case_13_18
  · exact case_13_19
  · exact case_13_20
  · exact case_13_21
  · exact case_13_22

#print axioms checked
end CortesCompactosDosOtimos23Parte13
