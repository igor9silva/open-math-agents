import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace ArvoreDosOtimos13Parte2
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_1_10 : ¬possible 15 184 (known 13) (family 15 12 4 1 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 1 10) 3 0x6068103c4817=true) ⟨xs,choices,ad⟩

private theorem case_1_11 : ¬possible 15 184 (known 13) (family 15 12 4 1 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 1 11) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_1_12 : ¬possible 15 184 (known 13) (family 15 12 4 1 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 1 12) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_2_2 : ¬possible 15 184 (known 13) (family 15 12 4 2 2) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 2 2) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_2_3 : ¬possible 15 184 (known 13) (family 15 12 4 2 3) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 2 3) 1 0x8aa=true) ⟨xs,choices,ad⟩

private theorem case_2_4 : ¬possible 15 184 (known 13) (family 15 12 4 2 4) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 2 4) 1 0x8aa=true) ⟨xs,choices,ad⟩

private theorem case_2_5 : ¬possible 15 184 (known 13) (family 15 12 4 2 5) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 2 5) 8 0x455022a811543050041f8e13810ae0855=true) ⟨xs,choices,ad⟩

private theorem case_2_6 : ¬possible 15 184 (known 13) (family 15 12 4 2 6) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 2 6) 128 0x101a8a0a4109c18450c011a0085008101708021a008a00e181220041401c703408232018940ac5078205d1023061485020081218008a0401154184618198c008402410230c108a0a8308e282b04550a0b8606c3830200210084d004180810010000c401650062c031a00810582812040c9804010225015240b0808040262804180106048606c082c3002840683044203a14170415410c818460426822a8805e185304550602820342807040d022a8502c28150c250409c203460050415861108064084e0c3086150115408aa1c2a06178308c08500c2a0419c60be0829141e0e068b03c20350c118a010115408aa18198e0683034280c18229a008700a3806040d860685054082b08148415010440863=true)

private theorem case_2_7 : ¬possible 15 184 (known 13) (family 15 12 4 2 7) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 2 7) 65 0x86314350218c40ac0829241c0815430c2200718018e01c10c65008241984150400438051c18100c840040012080b9a004700e2014141e04150701c581d200c88030302c086328040801c3012280518020e01cb03c380604130e150907208250c0a04064401a181414030c0107010680114100808860a4286718238618460a8383404120419410e808aa=true)

private theorem case_2_8 : ¬possible 15 184 (known 13) (family 15 12 4 2 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 2 8) 48 0x1c2b120b850c4101b2c049a008d002282230030606080023810140390004c00c400e20240808c906c086e1c2a020a4508848380c38861b470ac284c18178418840ae40020c2e9010410dc302e0832061c810e208871011020a020ca28710413041c8110208aa=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(1,10),(1,11),(1,12),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8)]
theorem checked : ∀ v∈pairs,¬possible 15 184 (known 13) (family 15 12 4 v.1 v.2) := by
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
end ArvoreDosOtimos13Parte2
