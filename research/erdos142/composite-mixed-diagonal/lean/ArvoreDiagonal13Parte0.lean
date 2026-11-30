import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal13Parte0
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_0_1 : ¬survives 15 185 (family 15 12 5 0 1) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 0 1) 0 0x0=true)

private theorem case_0_2 : ¬survives 15 185 (family 15 12 5 0 2) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 0 2) 0 0x0=true)

private theorem case_0_3 : ¬survives 15 185 (family 15 12 5 0 3) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 0 3) 1 0x8aa=true)

private theorem case_0_4 : ¬survives 15 185 (family 15 12 5 0 4) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 0 4) 1 0x8aa=true)

private theorem case_0_5 : ¬survives 15 185 (family 15 12 5 0 5) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 0 5) 1 0x8ab=true)

private theorem case_0_6 : ¬survives 15 185 (family 15 12 5 0 6) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 0 6) 20 0x455900f4109e08aa042990088d006080a1c12180441154283c0c2a100ec2010104718328202420a80863=true)

private theorem case_0_7 : ¬survives 15 185 (family 15 12 5 0 7) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 0 7) 25 0x382b1c158e0acd002180634018c00c8040080d28110a1c8c014500214009a0046008080d2812120e860c41061182a021d4101608ab=true)

private theorem case_0_8 : ¬survives 15 185 (family 15 12 5 0 8) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 0 8) 18 0x10da20701c230c1086084600134008a01cd00430490c378e1186092384c182b02208101a08ab=true)

private theorem case_0_9 : ¬survives 15 185 (family 15 12 5 0 9) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 0 9) 3 0xa01c101e4808=true)

private theorem case_0_10 : ¬survives 15 185 (family 15 12 5 0 10) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 0 10) 0 0x0=true)

def pairs : List (ℕ×ℕ) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10)]
theorem checked : ∀ v∈pairs,¬survives 15 185 (family 15 12 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_0_1
  · exact case_0_2
  · exact case_0_3
  · exact case_0_4
  · exact case_0_5
  · exact case_0_6
  · exact case_0_7
  · exact case_0_8
  · exact case_0_9
  · exact case_0_10

#print axioms checked
end ArvoreDiagonal13Parte0
