import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace ArvoreDosOtimos13Parte6
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_4_9 : ¬possible 15 184 (known 13) (family 15 12 4 4 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 4 9) 135 0xa19c40fa08911436820c8d004088e0422840c8c0141862102b021f4c01008321c1d040bc500e0836042390118801010341c270c12840e0186d241318020c0142027041918020c00e680224008e07c108a20633401020c8d00410290846061b4110268011c28821f0c01c48052c0a8e150c00e680214381801cd0042807300414018d002186820028e090503618270c0e821242070089404468809c600e68020813840e0208a107d14300e15030dc188a10380817c70a830600c450c064106c680104190c064907260091c27040e0108e087d0c460818060c0104710400a1b010fc205f28128a0f0108c60090422020c8204e282220240e150106668012c05841cc50d23851044a8a13010f820770821041d8112410830c4702230108608aa=true) ⟨xs,choices,ad⟩

private theorem case_4_10 : ¬possible 15 184 (known 13) (family 15 12 4 4 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 4 10) 50 0x80101036101a8a0b411181029340086230213808aa08469401c210068022005840dc604848021c100c05c808c182f340086208d00418752008940249020400a280308064700c181d0c1b880dc5024381f1c160609c700a303124048e0183038303308248c0ec20700845=true) ⟨xs,choices,ad⟩

private theorem case_4_11 : ¬possible 15 184 (known 13) (family 15 12 4 4 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 4 11) 26 0x7028401420168226490701834044c880d4d002380b24018623460bc383034008c07c407a30200c1a0426c607630271c03822a820700847=true) ⟨xs,choices,ad⟩

private theorem case_4_12 : ¬possible 15 184 (known 13) (family 15 12 4 4 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 4 12) 10 0x115268021c0b0c06cd0046801140d8e08c20700849=true) ⟨xs,choices,ad⟩

private theorem case_5_5 : ¬possible 15 184 (known 13) (family 15 12 4 5 5) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 5 5) 16 0x455080b0a01808aa20059a008701210470455022a88078600608239a008702c0856=true) ⟨xs,choices,ad⟩

private theorem case_5_6 : ¬possible 15 184 (known 13) (family 15 12 4 5 6) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 5 6) 84 0x2413140ac6036382408228e090801408641020140a830bc285c082a022a8308c400a180d8c17c605c404804550c11080464045141e140207060105414110609c000c6802280296020b0085008340104110407208aa1c0d0817ca00c380630029a008a00c600534008418470ac201e0455022a8b02c48230455022a81154403c102292058d00408aa3401101149046085008248a18010c808aa182f04180d002581634010214010cc305f101b0807c60040863=true)

def pairs : List (ℕ×ℕ) := [(4,9),(4,10),(4,11),(4,12),(5,5),(5,6)]
theorem checked : ∀ v∈pairs,¬possible 15 184 (known 13) (family 15 12 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_4_9
  · exact case_4_10
  · exact case_4_11
  · exact case_4_12
  · exact case_5_5
  · exact case_5_6

#print axioms checked
end ArvoreDosOtimos13Parte6
