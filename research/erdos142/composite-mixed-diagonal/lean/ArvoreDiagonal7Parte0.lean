import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal7Parte0
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_0_0 : ¬survives 9 59 (family 9 6 5 0 0) :=
  verify_sound (by decide +kernel : verify 9 59 (family 9 6 5 0 0) 1 0x831=true)

private theorem case_0_1 : ¬survives 9 59 (family 9 6 5 0 1) :=
  verify_sound (by decide +kernel : verify 9 59 (family 9 6 5 0 1) 1 0x831=true)

private theorem case_0_2 : ¬survives 9 59 (family 9 6 5 0 2) :=
  verify_sound (by decide +kernel : verify 9 59 (family 9 6 5 0 2) 1 0x833=true)

private theorem case_0_3 : ¬survives 9 59 (family 9 6 5 0 3) :=
  verify_sound (by decide +kernel : verify 9 59 (family 9 6 5 0 3) 22 0x104610210c1106088201018090c0f880584014180a0c0d8c024501a2806080386020100e081908110608c10420833=true)

private theorem case_0_4 : ¬survives 9 59 (family 9 6 5 0 4) :=
  verify_sound (by decide +kernel : verify 9 59 (family 9 6 5 0 4) 34 0x300828081003020781066181f1c0082080500c10050c010e00c100c280f08150a04c4030181414080202040041804100b8606c4018281304100806060140806040e8608c20560805=true)

private theorem case_0_5 : ¬survives 9 59 (family 9 6 5 0 5) :=
  verify_sound (by decide +kernel : verify 9 59 (family 9 6 5 0 5) 11 0x20a020442813100c0a0047006200214028608c10660807=true)

private theorem case_0_6 : ¬survives 9 59 (family 9 6 5 0 6) :=
  verify_sound (by decide +kernel : verify 9 59 (family 9 6 5 0 6) 2 0x1062300b=true)

private theorem case_1_1 : ¬survives 9 59 (family 9 6 5 1 1) :=
  verify_sound (by decide +kernel : verify 9 59 (family 9 6 5 1 1) 1 0x831=true)

private theorem case_1_2 : ¬survives 9 59 (family 9 6 5 1 2) :=
  verify_sound (by decide +kernel : verify 9 59 (family 9 6 5 1 2) 1 0x833=true)

private theorem case_1_3 : ¬survives 9 59 (family 9 6 5 1 3) :=
  verify_sound (by decide +kernel : verify 9 59 (family 9 6 5 1 3) 25 0x823081086088304408190c080606c50241011100c06060304220180c0a8806440222019040d060641048101008110608c10420833=true)

def pairs : List (ℕ×ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,1),(1,2),(1,3)]
theorem checked : ∀ v∈pairs,¬survives 9 59 (family 9 6 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_0_0
  · exact case_0_1
  · exact case_0_2
  · exact case_0_3
  · exact case_0_4
  · exact case_0_5
  · exact case_0_6
  · exact case_1_1
  · exact case_1_2
  · exact case_1_3

#print axioms checked
end ArvoreDiagonal7Parte0
