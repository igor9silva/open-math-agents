import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal19Parte9
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_5_15 : ¬survives 21 383 (family 21 18 5 5 15) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 5 15) 44 0x1034141c8326a48c804958e36481b6382b301710084c01448990c8284128f014500a20160c10470846089049f980b812545874341b120213006113f303206464c0245044341b12020804298022c089418820981078043d8418c10ec096b=true)

private theorem case_5_16 : ¬survives 21 383 (family 21 18 5 5 16) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 5 16) 14 0x504a2831280a0844cb11228f540031607080e0483f28220419c10f8087b=true)

private theorem case_5_17 : ¬survives 21 383 (family 21 18 5 5 17) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 5 17) 4 0x43d92194c0d06080=true)

private theorem case_6_6 : ¬survives 21 383 (family 21 18 5 6 6) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 6 6) 1 0x969=true)

private theorem case_6_7 : ¬survives 21 383 (family 21 18 5 6 7) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 6 7) 1 0x969=true)

private theorem case_6_8 : ¬survives 21 383 (family 21 18 5 6 8) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 6 8) 1 0x96b=true)

private theorem case_6_9 : ¬survives 21 383 (family 21 18 5 6 9) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 6 9) 43 0x25ac12d650951055902a8615828ab0c5aa600c110a28b1244c8a2ac313c08721c170418d3006086b0446841e0211210b71c62825ac12d240941c4e825a4812c50b504b58a32410e408894c0182214115e40c4045602340518a08cb=true)

def pairs : List (ℕ×ℕ) := [(5,15),(5,16),(5,17),(6,6),(6,7),(6,8),(6,9)]
theorem checked : ∀ v∈pairs,¬survives 21 383 (family 21 18 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_5_15
  · exact case_5_16
  · exact case_5_17
  · exact case_6_6
  · exact case_6_7
  · exact case_6_8
  · exact case_6_9

#print axioms checked
end ArvoreDiagonal19Parte9
