import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte10
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_10_17 : ¬possible 25 554 (known 23) (family 25 22 4 10 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 10 17) 60 0x10df066f8e0be686b04892c048135e29b10cd8104cd602009b54032a2244829648f904892c0481360591c58088a6c453608054580a1c1441222b01114d1aa09d5050091058080a690137e307b0471ac04c121618ed0cbb82658138021bf580aa2240c212091158088a68c536009ba14d7826b8134010e90482843b0142408e9=true) ⟨xs,choices,ad⟩

private theorem case_10_18 : ¬possible 25 554 (known 23) (family 25 22 4 10 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 10 18) 44 0x440e9c10c41aa706c289a10529700461085c01164456026319218af026d4b0f04840048798174c08e88264414a2074e08620d538360c578c210b80204da961e09080090f302e9811d104c882904ec0271c136e10ef087602848120e08e9=true) ⟨xs,choices,ad⟩

private theorem case_10_19 : ¬possible 25 554 (known 23) (family 25 22 4 10 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 10 19) 35 0x105a0929441685415ac054826458761ca7982c0f04680291076182bc31de18d8289d20260a27421a048360c574714a394e283d9a010e0a228a434358278021de0a1204e7043b0121208e9=true) ⟨xs,choices,ad⟩

private theorem case_10_20 : ¬possible 25 554 (known 23) (family 25 22 4 10 20) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 10 20) 33 0x31925c01047d8d1e4b80114ca921590052396630408639c320811e934788a6c0d1e2610718bd0e2948290210130239a06ce0a2686b04fc90128142410ef087602794121608e9=true) ⟨xs,choices,ad⟩

private theorem case_10_21 : ¬possible 25 554 (known 23) (family 25 22 4 10 21) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 10 21) 15 0xa6c06324b8012c3c027e97004605d2c509034ce12e68030876027f0121a08e9=true) ⟨xs,choices,ad⟩

private theorem case_10_22 : ¬possible 25 554 (known 23) (family 25 22 4 10 22) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 10 22) 11 0x2e0097002708e10618c254b0f0704244359e0a011d2090f=true) ⟨xs,choices,ad⟩

private theorem case_11_11 : ¬possible 25 554 (known 23) (family 25 22 4 11 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 11) 17 0xc242b2e008423021014037123c5700428ea1080923b8f14c11110480024a9601c0a12=true)

private theorem case_11_12 : ¬possible 25 554 (known 23) (family 25 22 4 11 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 12) 69 0x191d109218428004ab801186d28078d06c782d18631c1e1602400265c008c368a22268333415800357004391930551c249700230da4014ae008001c391928758e2952062513a206ea402d700480293470a2158f13028a4105d86438b17cb00f149796358321aa8083c25843b0b10c08ff580716091700230da242b1c238912a683614580a37431a658be2c498250414240900=true)

private theorem case_11_13 : ¬possible 25 554 (known 23) (family 25 22 4 11 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 13) 49 0x88414c00824dd6020787240091221cd00428a40c77082f821d860472049ac038126eb01020499e05c001e39195c012e009002250951c4caa028a0f628ac30058a2f871226023146ca0040323aa80b5808121f01258504f1062140e021d208ff10610256014240900=true)

def pairs : List (ℕ×ℕ) := [(10,17),(10,18),(10,19),(10,20),(10,21),(10,22),(11,11),(11,12),(11,13)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_10_17
  · exact case_10_18
  · exact case_10_19
  · exact case_10_20
  · exact case_10_21
  · exact case_10_22
  · exact case_11_11
  · exact case_11_12
  · exact case_11_13

#print axioms checked
end CortesCompactosDosOtimos23Parte10
