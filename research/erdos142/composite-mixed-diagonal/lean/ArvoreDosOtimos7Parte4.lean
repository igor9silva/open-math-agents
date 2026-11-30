import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace ArvoreDosOtimos7Parte4
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_3_5 : ¬possible 9 58 (known 7) (family 9 6 4 3 5) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 58 (known 7) (family 9 6 4 3 5) 84 0x1008020a0403028041001020804030280e140082098302c3002040a02058401628051c00840a4104c1029100108034501c1813040a8a008401a10180c090602c2020380108108e008600c30040c0a080404032380210020c018401620041c008a01450020817040b0a0143024101e080808008600c1808100608040700410170410040a4202e28050c0588068303e10100003840a02050101f040b860805024201a040c8805c502438020c088209030180832=true)

private theorem case_3_6 : ¬possible 9 58 (known 7) (family 9 6 4 3 6) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 58 (known 7) (family 9 6 4 3 6) 67 0x80404020380110068805c104208311008060884020201908108e008103c180c0418060845018280110070c0185018101b0c0b060741060181908100e004102830051405840605008280a040f82060401a201410020c004102a08220c0c0205c303a181d14060a014202a1820040c0c010401c00081402060641062081910098c014402218191c010404820320824=true)

private theorem case_4_4 : ¬possible 9 58 (known 7) (family 9 6 4 4 4) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 58 (known 7) (family 9 6 4 4 4) 57 0x28011c00820c410622811100c8a014001e18121c00840a8106230011c010a0144030081e10060e004700420190c0a080601040280510080e008401a1820041584080103c3801040f08034303e082c0c108c004003420181c010805c600c280e040f8408010401019140886068103c181214008e004105a1029=true)

private theorem case_4_5 : ¬possible 9 58 (known 7) (family 9 6 4 4 5) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 58 (known 7) (family 9 6 4 4 5) 45 0x300118030004010523001100c0c0044016280e08148209c203c280e100c8408020540820100c8a044303418121c0088034103c2805100c0408050023801140884078501c082008100e008700230010c100207c103a1811100c040a430420832=true)

private theorem case_4_6 : ¬possible 9 58 (known 7) (family 9 6 4 4 6) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 58 (known 7) (family 9 6 4 4 6) 54 0x5018181d0813840a8500238011803040786004201318030a0082040082918008c00840183801040f8406c500a201404150c018203c30021400840642040082b04180006c204e2802180300070204e3001100580044104018121c0082078401a182104160c018203c300214008406c2040082d=true)

private theorem case_5_5 : ¬possible 9 58 (known 7) (family 9 6 4 5 5) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 9 58 (family 9 6 4 5 5) 4 0x41388060501c3801=true) ⟨xs,choices,ad⟩

private theorem case_5_6 : ¬possible 9 58 (known 7) (family 9 6 4 5 6) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 9 58 (family 9 6 4 5 6) 3 0x20a0501c3002=true) ⟨xs,choices,ad⟩

private theorem case_6_6 : ¬possible 9 58 (known 7) (family 9 6 4 6 6) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 9 58 (family 9 6 4 6 6) 0 0x0=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(3,5),(3,6),(4,4),(4,5),(4,6),(5,5),(5,6),(6,6)]
theorem checked : ∀ v∈pairs,¬possible 9 58 (known 7) (family 9 6 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_3_5
  · exact case_3_6
  · exact case_4_4
  · exact case_4_5
  · exact case_4_6
  · exact case_5_5
  · exact case_5_6
  · exact case_6_6

#print axioms checked
end ArvoreDosOtimos7Parte4
