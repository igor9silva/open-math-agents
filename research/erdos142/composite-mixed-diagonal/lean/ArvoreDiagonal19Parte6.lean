import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal19Parte6
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_4_15 : ¬survives 21 383 (family 21 18 5 4 15) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 4 15) 19 0x101687090489830311a140807c105234020a0e4d06c680a100a14024a05e1052240c024fc12d60865=true)

private theorem case_4_16 : ¬survives 21 383 (family 21 18 5 4 16) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 4 16) 3 0x844cb11228f5=true)

private theorem case_5_6 : ¬survives 21 383 (family 21 18 5 5 6) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 5 6) 1 0x969=true)

private theorem case_5_7 : ¬survives 21 383 (family 21 18 5 5 7) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 5 7) 1 0x969=true)

private theorem case_5_8 : ¬survives 21 383 (family 21 18 5 5 8) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 5 8) 1 0x96b=true)

private theorem case_5_9 : ¬survives 21 383 (family 21 18 5 5 9) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 5 9) 71 0x25ac517c5879144b825ac217450b54c01825aca16a40b414590a2c42144980304b5a600c914e20a81c500818c40ca205228052600d202e085b04b58c2ec214410ba04b59814012d618b74c018a14c90484808084d042e820f44808085b9411d202c096b04b5942d412d670563833142d410b6980314588a20c12d6096b185d8216d300608af2062022b011a028c50831821d810da08cb=true)

def pairs : List (ℕ×ℕ) := [(4,15),(4,16),(5,6),(5,7),(5,8),(5,9)]
theorem checked : ∀ v∈pairs,¬survives 21 383 (family 21 18 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_4_15
  · exact case_4_16
  · exact case_5_6
  · exact case_5_7
  · exact case_5_8
  · exact case_5_9

#print axioms checked
end ArvoreDiagonal19Parte6
