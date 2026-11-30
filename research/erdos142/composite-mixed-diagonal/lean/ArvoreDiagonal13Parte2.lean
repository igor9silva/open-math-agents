import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal13Parte2
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_1_10 : ¬survives 15 185 (family 15 12 5 1 10) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 10) 3 0xc050103c4817=true)

private theorem case_1_11 : ¬survives 15 185 (family 15 12 5 1 11) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 11) 0 0x0=true)

private theorem case_1_12 : ¬survives 15 185 (family 15 12 5 1 12) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 1 12) 0 0x0=true)

private theorem case_2_2 : ¬survives 15 185 (family 15 12 5 2 2) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 2 2) 0 0x0=true)

private theorem case_2_3 : ¬survives 15 185 (family 15 12 5 2 3) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 2 3) 1 0x8aa=true)

private theorem case_2_4 : ¬survives 15 185 (family 15 12 5 2 4) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 2 4) 1 0x8aa=true)

private theorem case_2_5 : ¬survives 15 185 (family 15 12 5 2 5) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 2 5) 1 0x8ab=true)

private theorem case_2_6 : ¬survives 15 185 (family 15 12 5 2 6) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 2 6) 85 0x8aa04558616c115408aa10160412cd006281d040a06078c00a2813140406018203208112c0e880dc40a2380c30080a0ac109c282b3401860281022082d045590108400660053008020a811561055300302144b01020041403880106008082d140906068104818470c2a022a811541048241c86090204c303f04120816c208e306504559607830362035100d0a024115408aa18198e0683034281104550c0cc7018380d040d860685054082b08148415010440863=true)

private theorem case_2_7 : ¬survives 15 185 (family 15 12 5 2 7) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 2 7) 59 0xe120609a286f181c920e810f01066083308158c0202014042f08010302c40191c030e11850ac30642c030800cb03c1066142b1607420cc384634018805020cc384628120607cd002180234018c00c702830101c03920e46022280e1c040a0046008580734008a08060a41864182702098608e38420c328209010e608ab=true)

private theorem case_2_8 : ¬survives 15 185 (family 15 12 5 2 8) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 2 8) 64 0x4098c018b012580934011a004300e6801200102058204c1802340090008d004281304140819070602058340186060300438101c048c030d00640061c170c0302034400120019a00c5028400318110e064a01a0829201f861c4609c086f14070c010302e30241c158e120105030470439861fc80841858181a82218104e28710413041c8110208ab=true)

def pairs : List (ℕ×ℕ) := [(1,10),(1,11),(1,12),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8)]
theorem checked : ∀ v∈pairs,¬survives 15 185 (family 15 12 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_1_10
  · exact case_1_11
  · exact case_1_12
  · exact case_2_2
  · exact case_2_3
  · exact case_2_4
  · exact case_2_5
  · exact case_2_6
  · exact case_2_7
  · exact case_2_8

#print axioms checked
end ArvoreDiagonal13Parte2
