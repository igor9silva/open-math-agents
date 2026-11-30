import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal13Parte4
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_3_9 : ¬survives 15 185 (family 15 12 5 3 9) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 3 9) 78 0x60b66802083f041c430ca181b0c14100fc110068031033860a0a03e08910c081801c30e428671c020a02c205008370410060c4303e181f24028e07c4008187114150c0405012400214070c01010482824101206068304e60060c39100783030186520070607c503a3803041d060c4304e083c04100c0b0303e48021c08841fc80545004041d100383054102020018a0642062381118060e024500e1027044682230106c08ab=true)

private theorem case_3_10 : ¬survives 15 185 (family 15 12 5 3 10) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 3 10) 42 0x211228683401061fc60c4187934011a00c403428280c140a17c20fc3842100f060a81048481018088e04c104c1828280492004703e50021405880344050083c1006020804064201b080f0e0107026200a28010606c20520838=true)

private theorem case_3_11 : ¬survives 15 185 (family 15 12 5 3 11) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 3 11) 11 0xa0b8805a108e084e96028a00408283401822ac2056083a=true)

private theorem case_3_12 : ¬survives 15 185 (family 15 12 5 3 12) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 3 12) 3 0xe0c09058083c=true)

private theorem case_4_4 : ¬survives 15 185 (family 15 12 5 4 4) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 4 4) 1 0x8aa=true)

private theorem case_4_5 : ¬survives 15 185 (family 15 12 5 4 5) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 4 5) 1 0x8ab=true)

private theorem case_4_6 : ¬survives 15 185 (family 15 12 5 4 6) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 4 6) 17 0x8aa0455822ac50b630640432822a8115608ab1c2b060e03072104718260219860ca0863=true)

private theorem case_4_7 : ¬survives 15 185 (family 15 12 5 4 7) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 4 7) 82 0x40de287204318c0fc605660060c290a150c00e60080819840e8b00e48170421180146056303f081d081142074483a14238217020b0285b082c1a004504e103f042f120e8c00e083504229a00c40ac30521439820fc70ac285c142d8e15850d6085e183088034c01228191c0218020306218230423840e02096402034008e00c20cc0832140c86070c012084b1c2102198304a181b3004840a4208e10380c2c860e01084103f0830821d810e808ab=true)

private theorem case_4_8 : ¬survives 15 185 (family 15 12 5 4 8) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 4 8) 82 0x60b4304d1c27021b030d6206904378616c50a8600a101a861109074285418268c168709c2853100d8c088901c0836300498028d00208450436021b8603e282e1c2416028404830200c318c0e4303e280e1c01020cca016380334008210c609668013004880702058103704398607cd002182a08128605c6028185b0439021cc1064680130048a0c8303e68010c0f98024500e10321c038211c108420580442880e44070084a083a02104110208ab=true)

def pairs : List (ℕ×ℕ) := [(3,9),(3,10),(3,11),(3,12),(4,4),(4,5),(4,6),(4,7),(4,8)]
theorem checked : ∀ v∈pairs,¬survives 15 185 (family 15 12 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_3_9
  · exact case_3_10
  · exact case_3_11
  · exact case_3_12
  · exact case_4_4
  · exact case_4_5
  · exact case_4_6
  · exact case_4_7
  · exact case_4_8

#print axioms checked
end ArvoreDiagonal13Parte4
