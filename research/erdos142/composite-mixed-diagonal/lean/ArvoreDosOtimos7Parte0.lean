import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace ArvoreDosOtimos7Parte0
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_0_0 : ¬possible 9 58 (known 7) (family 9 6 4 0 0) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 9 58 (family 9 6 4 0 0) 1 0x831=true) ⟨xs,choices,ad⟩

private theorem case_0_1 : ¬possible 9 58 (known 7) (family 9 6 4 0 1) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 9 58 (family 9 6 4 0 1) 1 0x831=true) ⟨xs,choices,ad⟩

private theorem case_0_2 : ¬possible 9 58 (known 7) (family 9 6 4 0 2) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 9 58 (family 9 6 4 0 2) 4 0xc0b8206c40320832=true) ⟨xs,choices,ad⟩

private theorem case_0_3 : ¬possible 9 58 (known 7) (family 9 6 4 0 3) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 58 (known 7) (family 9 6 4 0 3) 52 0x100c88064403220190000860080000001204028a0147004100410070c028403420190c0e88038301a0805080c8605c20400822081082020300e28050c0702060304210080c0386038301c3006140908040600c2801080b8603840202811080386020100e081904118608810400832=true)

private theorem case_0_4 : ¬possible 9 58 (known 7) (family 9 6 4 0 4) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 58 (known 7) (family 9 6 4 0 4) 84 0x41904084302430060c090e00430061005040f0803430420806100c0a02820540831100b8604c10643007100b8801440041804040406084501c201a0c090806410401821040f8605c20541820041686088204010290419040842036300100050e0040012200d0c1088060501418021c008a018205408310418880644032280118028607c501c101e0c098e00430081821100b8a00430042810041006084103e200a100c860543044081d0811040a410120805=true)

private theorem case_0_5 : ¬possible 9 58 (known 7) (family 9 6 4 0 5) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 9 58 (family 9 6 4 0 5) 19 0x600c5008180310010a014104c20180414060847002180408100c010700220030404840a410640807=true) ⟨xs,choices,ad⟩

private theorem case_0_6 : ¬possible 9 58 (known 7) (family 9 6 4 0 6) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 9 58 (family 9 6 4 0 6) 3 0xa004600a0809=true) ⟨xs,choices,ad⟩

private theorem case_1_1 : ¬possible 9 58 (known 7) (family 9 6 4 1 1) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 9 58 (family 9 6 4 1 1) 1 0x831=true) ⟨xs,choices,ad⟩

private theorem case_1_2 : ¬possible 9 58 (known 7) (family 9 6 4 1 2) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 9 58 (family 9 6 4 1 2) 4 0xc0b8206c40320832=true) ⟨xs,choices,ad⟩

private theorem case_1_3 : ¬possible 9 58 (known 7) (family 9 6 4 1 3) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 58 (known 7) (family 9 6 4 1 3) 87 0xe0082004280504030000860120803140284010002638020c010600860123802100382034300408031c01000607004280508058e008500a300a14088a04450221007140286040401c1806140286040403228110c0b82068601220070c1082040501c20190c068a0382022201a0c1004080104410210c0e8805c302e20180c108406c30422019140904044304220180c0c08064202e20171c010a014301c281208108c004500a2811080c8605c1048101004118608810400832=true)

def pairs : List (ℕ×ℕ) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,1),(1,2),(1,3)]
theorem checked : ∀ v∈pairs,¬possible 9 58 (known 7) (family 9 6 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_0_0
  · exact case_0_1
  · exact case_0_2
  · exact case_0_3
  · exact case_0_4
  · exact case_0_5
  · exact case_0_6
  · exact case_1_1
  · exact case_1_2
  · exact case_1_3

#print axioms checked
end ArvoreDosOtimos7Parte0
