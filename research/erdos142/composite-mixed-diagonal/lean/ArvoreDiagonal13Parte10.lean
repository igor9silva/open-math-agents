import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal13Parte10
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_9_11 : ¬survives 15 185 (family 15 12 5 9 11) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 9 11) 0 0x0=true)

private theorem case_9_12 : ¬survives 15 185 (family 15 12 5 9 12) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 9 12) 0 0x0=true)

private theorem case_10_10 : ¬survives 15 185 (family 15 12 5 10 10) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 10 10) 0 0x0=true)

private theorem case_10_11 : ¬survives 15 185 (family 15 12 5 10 11) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 10 11) 0 0x0=true)

private theorem case_10_12 : ¬survives 15 185 (family 15 12 5 10 12) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 10 12) 0 0x0=true)

def pairs : List (ℕ×ℕ) := [(9,11),(9,12),(10,10),(10,11),(10,12)]
theorem checked : ∀ v∈pairs,¬survives 15 185 (family 15 12 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact case_9_11
  · exact case_9_12
  · exact case_10_10
  · exact case_10_11
  · exact case_10_12

#print axioms checked
end ArvoreDiagonal13Parte10
