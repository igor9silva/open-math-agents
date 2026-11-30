import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal19Parte0
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_0_6 : ¬survives 21 383 (family 21 18 5 0 6) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 0 6) 1 0x969=true)

private theorem case_0_7 : ¬survives 21 383 (family 21 18 5 0 7) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 0 7) 1 0x969=true)

private theorem case_0_8 : ¬survives 21 383 (family 21 18 5 0 8) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 0 8) 1 0x96b=true)

private theorem case_0_9 : ¬survives 21 383 (family 21 18 5 0 9) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 0 9) 8 0x28239820012d608af343d140d01196080f=true)

private theorem case_0_10 : ¬survives 21 383 (family 21 18 5 0 10) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 0 10) 24 0x4621e149004230721839120106014604f1055a60053006300944121812c90e208c4145f0c27cd06c081210468431011ba080f=true)

private theorem case_0_11 : ¬survives 21 383 (family 21 18 5 0 11) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 0 11) 14 0xe0b640aa382d902a85010400704098a36011ac684a086c823d012d60812=true)

private theorem case_0_12 : ¬survives 21 383 (family 21 18 5 0 12) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 0 12) 3 0x6014800e0815=true)

private theorem case_1_6 : ¬survives 21 383 (family 21 18 5 1 6) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 1 6) 1 0x969=true)

private theorem case_1_7 : ¬survives 21 383 (family 21 18 5 1 7) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 1 7) 1 0x969=true)

private theorem case_1_8 : ¬survives 21 383 (family 21 18 5 1 8) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 1 8) 1 0x96b=true)

def pairs : List (ℕ×ℕ) := [(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(1,6),(1,7),(1,8)]
theorem checked : ∀ v∈pairs,¬survives 21 383 (family 21 18 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_0_6
  · exact case_0_7
  · exact case_0_8
  · exact case_0_9
  · exact case_0_10
  · exact case_0_11
  · exact case_0_12
  · exact case_1_6
  · exact case_1_7
  · exact case_1_8

#print axioms checked
end ArvoreDiagonal19Parte0
