import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal19Parte26
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_11_14 : ¬survives 21 383 (family 21 18 5 11 14) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 11 14) 3 0x43109088288c=true)

private theorem case_11_15 : ¬survives 21 383 (family 21 18 5 11 15) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 11 15) 3 0x43109088288c=true)

private theorem case_11_16 : ¬survives 21 383 (family 21 18 5 11 16) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 11 16) 3 0x82c49088288c=true)

private theorem case_11_17 : ¬survives 21 383 (family 21 18 5 11 17) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 11 17) 3 0x82c49088288c=true)

private theorem case_11_18 : ¬survives 21 383 (family 21 18 5 11 18) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 11 18) 3 0x82c49088288c=true)

def pairs : List (ℕ×ℕ) := [(11,14),(11,15),(11,16),(11,17),(11,18)]
theorem checked : ∀ v∈pairs,¬survives 21 383 (family 21 18 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact case_11_14
  · exact case_11_15
  · exact case_11_16
  · exact case_11_17
  · exact case_11_18

#print axioms checked
end ArvoreDiagonal19Parte26
