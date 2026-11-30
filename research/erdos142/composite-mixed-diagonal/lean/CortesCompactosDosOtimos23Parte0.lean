import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte0
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_0_8 : ¬possible 25 554 (known 23) (family 25 22 4 0 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 0 8) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_0_9 : ¬possible 25 554 (known 23) (family 25 22 4 0 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 0 9) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_0_10 : ¬possible 25 554 (known 23) (family 25 22 4 0 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 0 10) 4 0x147b9842412260a12=true) ⟨xs,choices,ad⟩

private theorem case_0_11 : ¬possible 25 554 (known 23) (family 25 22 4 0 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 0 11) 13 0x10000080406018b802401488460f14c407d383c0240812540a12=true)

private theorem case_0_12 : ¬possible 25 554 (known 23) (family 25 22 4 0 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 0 12) 22 0x3400190800943d10052181014078a040700a08172c6b2e00481f660cd3c2c844783218681b3c58024f4102a0919=true)

private theorem case_0_13 : ¬possible 25 554 (known 23) (family 25 22 4 0 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 0 13) 9 0x38063001a21e4227a588b384e02550102e0930=true) ⟨xs,choices,ad⟩

private theorem case_0_14 : ¬possible 25 554 (known 23) (family 25 22 4 0 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 0 14) 3 0x8444b0ec701b=true) ⟨xs,choices,ad⟩

private theorem case_1_8 : ¬possible 25 554 (known 23) (family 25 22 4 1 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 1 8) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_1_9 : ¬possible 25 554 (known 23) (family 25 22 4 1 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 1 9) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_1_10 : ¬possible 25 554 (known 23) (family 25 22 4 1 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 1 10) 4 0x147b9842412260a12=true) ⟨xs,choices,ad⟩

private theorem case_1_11 : ¬possible 25 554 (known 23) (family 25 22 4 1 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 1 11) 18 0x4080f2c0108040900cb8021c0d0e294803e481d384708460f14c20d938430241012540a12=true)

private theorem case_1_12 : ¬possible 25 554 (known 23) (family 25 22 4 1 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 1 12) 32 0x5c0096011700450f428758a088501e38055c008c034003650f440148e01c800258045c00860287044082e2c6b103ec51b4111e206e923f8912609410509020b0127a091b=true)

private theorem case_1_13 : ¬possible 25 554 (known 23) (family 25 22 4 1 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 1 13) 18 0x502838075c012e0041024b8013001820c0c154587644388e2a81424191f3420825501264082e=true) ⟨xs,choices,ad⟩

private theorem case_1_14 : ¬possible 25 554 (known 23) (family 25 22 4 1 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 1 14) 11 0x1007050545876109d98214521030da08a5025ac12920830=true) ⟨xs,choices,ad⟩

private theorem case_1_15 : ¬possible 25 554 (known 23) (family 25 22 4 1 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 1 15) 3 0x84e4d0b07042=true) ⟨xs,choices,ad⟩

private theorem case_2_8 : ¬possible 25 554 (known 23) (family 25 22 4 2 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 2 8) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_2_9 : ¬possible 25 554 (known 23) (family 25 22 4 2 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 2 9) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_2_10 : ¬possible 25 554 (known 23) (family 25 22 4 2 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 2 10) 4 0x147b9842412260a12=true) ⟨xs,choices,ad⟩

private theorem case_2_11 : ¬possible 25 554 (known 23) (family 25 22 4 2 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 2 11) 20 0x1c02840ac903a000318062e008a036980904210e0e09068708e147b9e298222258ea38430241812540a12=true)

private theorem case_2_12 : ¬possible 25 554 (known 23) (family 25 22 4 2 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 2 12) 38 0x10022b0051803ae004606a102d5c00ac010003820015c00a8020a0908879541912020502080115c008e088700a281030008c0d4e020301220080c364a22240952c6b1c1d0f10808453c2d0247412820a12=true)

def pairs : List (ℕ×ℕ) := [(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(2,8),(2,9),(2,10),(2,11),(2,12)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_0_8
  · exact case_0_9
  · exact case_0_10
  · exact case_0_11
  · exact case_0_12
  · exact case_0_13
  · exact case_0_14
  · exact case_1_8
  · exact case_1_9
  · exact case_1_10
  · exact case_1_11
  · exact case_1_12
  · exact case_1_13
  · exact case_1_14
  · exact case_1_15
  · exact case_2_8
  · exact case_2_9
  · exact case_2_10
  · exact case_2_11
  · exact case_2_12

#print axioms checked
end CortesCompactosDosOtimos23Parte0
