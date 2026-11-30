import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte9
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_9_22 : ¬possible 25 554 (known 23) (family 25 22 4 9 22) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 22) 9 0x800b204a82841700298392c459e028c15008f7=true) ⟨xs,choices,ad⟩

private theorem case_10_10 : ¬possible 25 554 (known 23) (family 25 22 4 10 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 10 10) 5 0x28ea58069842412260a12=true) ⟨xs,choices,ad⟩

private theorem case_10_11 : ¬possible 25 554 (known 23) (family 25 22 4 10 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 10 11) 41 0xb802540c94131307258bc3067ae008001638a53847200a520d848f1286b164884244900d146c903b8222258b25807103b861e4b8024c1c8e1f9500c10d72c5e023a1601a5802106c902a481dc58b22c5f023a412540a12=true)

private theorem case_10_12 : ¬possible 25 554 (known 23) (family 25 22 4 10 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 10 12) 83 0x10365601ab00e0876162c8a206210f048a9440c421e5918208f0a4ece084b80100122e00451b480292060963ad601a40ef2c59162f821deb00e0c90903d8a274191f1c9004500826c682b306d963acc214090e08938250900aa883e4412944e8a15458b208888246c21d2b00e048e884906274210c2c5f2c034323a20c24c2782454128a21394c05921f120d850d6208a2c034c1fa210d0489962f9601ab01108778241421d8111e109d82504142408e9=true)

private theorem case_10_13 : ¬possible 25 554 (known 23) (family 25 22 4 10 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 10 13) 80 0x2c6b182c0621a21562494ac0343248293d0cab064f4a1ac58be580794444829019540c9f2c03031ba18f10c92ac034321c193c08a0024f0227a80293035123b091e248f3088f085544230b00e1086824fd601c58c010972e005601ca80b04899601c227a110330009802c220418d10874a615d002228da1c57122a4a1260940540516301601e60c53c1a0e29cb12609420c689613c222028be14488434821b210ec048502560142408e9=true) ⟨xs,choices,ad⟩

private theorem case_10_14 : ¬possible 25 554 (known 23) (family 25 22 4 10 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 10 14) 62 0x3278b0113039025416018603c1075043a5601c191914568a3281202b00d04a8ac038521e095508ab84558425ca80d58080a479601e10d254058251c82be316918b0843b0227a21274435ac049601e584f241a0436421d8110508a804529601eb00d185e1a06cd00428d75806ac03c222210ec5808044c4d006b0110485025bc142408e9=true) ⟨xs,choices,ad⟩

private theorem case_10_15 : ¬possible 25 554 (known 23) (family 25 22 4 10 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 10 15) 36 0x58068a3a9601e114b14760a3a81202b00d5807025a822da290f08b7025b87232414a04c4825b031ba210d0c6596194d03828ea3401863c5602219515808865556020b012048502618142408e9=true) ⟨xs,choices,ad⟩

private theorem case_10_16 : ¬possible 25 554 (known 23) (family 25 22 4 10 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 10 16) 19 0x26096020393e18bb0267c4218190e5808884041226b0120485026241206099d0509043a421d408e9=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(9,22),(10,10),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_9_22
  · exact case_10_10
  · exact case_10_11
  · exact case_10_12
  · exact case_10_13
  · exact case_10_14
  · exact case_10_15
  · exact case_10_16

#print axioms checked
end CortesCompactosDosOtimos23Parte9
