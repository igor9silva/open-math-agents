import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal13Parte1
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_0_11 : ¬survives 15 185 (family 15 12 5 0 11) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 0 11) 0 0x0=true)

private theorem case_1_1 : ¬survives 15 185 (family 15 12 5 1 1) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 1) 0 0x0=true)

private theorem case_1_2 : ¬survives 15 185 (family 15 12 5 1 2) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 2) 0 0x0=true)

private theorem case_1_3 : ¬survives 15 185 (family 15 12 5 1 3) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 3) 1 0x8aa=true)

private theorem case_1_4 : ¬survives 15 185 (family 15 12 5 1 4) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 4) 1 0x8aa=true)

private theorem case_1_5 : ¬survives 15 185 (family 15 12 5 1 5) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 5) 1 0x8ab=true)

private theorem case_1_6 : ¬survives 15 185 (family 15 12 5 1 6) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 6) 35 0x22a8115408ab1c0e881181032203b10288205c115408ab0c2d880d47048084e140806064505618470c2a18044115408aa101d8c0fc40b6101308238c1945022181a040f04150102c0863=true)

private theorem case_1_7 : ¬survives 15 185 (family 15 12 5 1 7) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 7) 39 0xa0c0508e3848043188158902e403d28120e0ac100c6803080c0a014600668011409100e0103218521810960705002100a08298a0e0c014280634011a00460220819142b0c138608e3842040c0419c10e808ab=true)

private theorem case_1_8 : ¬survives 15 185 (family 15 12 5 1 8) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 8) 24 0x43786018d0066801200396024302c4034142b1a00c30da680214038e00c10e44827140a1009c20e41865201002208103408ab=true)

private theorem case_1_9 : ¬survives 15 185 (family 15 12 5 1 9) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 9) 22 0x10fa28540c328e1202102088f14320a1905022301418320a1cc40e8188e14390a12c20e4384e1832822341156081c=true)

def pairs : List (ℕ×ℕ) := [(0,11),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9)]
theorem checked : ∀ v∈pairs,¬survives 15 185 (family 15 12 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_0_11
  · exact case_1_1
  · exact case_1_2
  · exact case_1_3
  · exact case_1_4
  · exact case_1_5
  · exact case_1_6
  · exact case_1_7
  · exact case_1_8
  · exact case_1_9

#print axioms checked
end ArvoreDiagonal13Parte1
