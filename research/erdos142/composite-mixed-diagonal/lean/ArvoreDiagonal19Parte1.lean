import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal19Parte1
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_1_9 : ¬survives 21 383 (family 21 18 5 1 9) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 1 9) 9 0x96b04b5825a4d0d6605d2c28142d8104408cb=true)

private theorem case_1_10 : ¬survives 21 383 (family 21 18 5 1 10) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 1 10) 34 0x415640a304072600c303e30092002a600480307847302c8a348300210121001260093002901728239e148313c5885183892264b0b418b7045f94208619210e518628432011ba0823=true)

private theorem case_1_11 : ¬survives 21 383 (family 21 18 5 1 11) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 1 11) 30 0x31748820080c8403cb014780d041306088c0ac5034203c2600ca068800e4c00901e13004503440071001ca006308f105d90068b06c584d086c823d01046096b=true)

private theorem case_1_12 : ¬survives 21 383 (family 21 18 5 1 12) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 1 12) 13 0x30eb38310801cd022301a200e0a3b411dc685f08760242412d60828=true)

private theorem case_1_13 : ¬survives 21 383 (family 21 18 5 1 13) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 1 13) 3 0x608c10546020=true)

private theorem case_2_6 : ¬survives 21 383 (family 21 18 5 2 6) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 2 6) 1 0x969=true)

private theorem case_2_7 : ¬survives 21 383 (family 21 18 5 2 7) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 2 7) 1 0x969=true)

private theorem case_2_8 : ¬survives 21 383 (family 21 18 5 2 8) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 2 8) 1 0x96b=true)

private theorem case_2_9 : ¬survives 21 383 (family 21 18 5 2 9) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 2 9) 9 0x96b04b5942d4a08e58713437142d8106a08cb=true)

private theorem case_2_10 : ¬survives 21 383 (family 21 18 5 2 10) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 2 10) 96 0x4b58e314216e18cc105d825acc0963867080c9803020089802480b9029cc09a08e0382e842d8316c287d1010040d0601468221c580e1a8d01c400530259229c1188505a382d94164a01430bb480b02318f0925813140f96134f04608c40c5ba00a47010600a30078a070504a20140c008c024304618b61814020f0102e20ab382d842dd3006288c381ca600cc09e387b2038862d84156980104621c02c5118201d24020605c601428250c5b1001c600438040c160a028300a382b081a040885062083810488432011ba0836=true)

def pairs : List (ℕ×ℕ) := [(1,9),(1,10),(1,11),(1,12),(1,13),(2,6),(2,7),(2,8),(2,9),(2,10)]
theorem checked : ∀ v∈pairs,¬survives 21 383 (family 21 18 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_1_9
  · exact case_1_10
  · exact case_1_11
  · exact case_1_12
  · exact case_1_13
  · exact case_2_6
  · exact case_2_7
  · exact case_2_8
  · exact case_2_9
  · exact case_2_10

#print axioms checked
end ArvoreDiagonal19Parte1
