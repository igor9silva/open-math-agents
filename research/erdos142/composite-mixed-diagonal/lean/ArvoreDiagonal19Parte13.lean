import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal19Parte13
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_6_16 : ¬survives 21 383 (family 21 18 5 6 16) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 6 16) 36 0x3c2926005300411464c00824fd30049803101c9a0e090b628fb10840e34880aa50580c3d1402840a419430ca1021c930061156183902240309828252804a600830ce48242009881e420f4088d=true)

private theorem case_6_17 : ¬survives 21 383 (family 21 18 5 6 17) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 6 17) 11 0x25593004501f24181a0b4506a28634c01825ac20f40891=true)

private theorem case_6_18 : ¬survives 21 383 (family 21 18 5 6 18) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 6 18) 3 0x224451166089=true)

private theorem case_7_7 : ¬survives 21 383 (family 21 18 5 7 7) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 7 7) 1 0x969=true)

private theorem case_7_8 : ¬survives 21 383 (family 21 18 5 7 8) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 7 8) 1 0x96b=true)

private theorem case_7_9 : ¬survives 21 383 (family 21 18 5 7 9) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 7 9) 13 0x96b04b5825ac417e08d01c62825ac12d628c9206202340518a08cb=true)

def pairs : List (ℕ×ℕ) := [(6,16),(6,17),(6,18),(7,7),(7,8),(7,9)]
theorem checked : ∀ v∈pairs,¬survives 21 383 (family 21 18 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_6_16
  · exact case_6_17
  · exact case_6_18
  · exact case_7_7
  · exact case_7_8
  · exact case_7_9

#print axioms checked
end ArvoreDiagonal19Parte13
