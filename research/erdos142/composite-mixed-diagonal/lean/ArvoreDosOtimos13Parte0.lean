import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace ArvoreDosOtimos13Parte0
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_0_1 : ¬possible 15 184 (known 13) (family 15 12 4 0 1) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 0 1) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_0_2 : ¬possible 15 184 (known 13) (family 15 12 4 0 2) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 0 2) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_0_3 : ¬possible 15 184 (known 13) (family 15 12 4 0 3) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 0 3) 1 0x8aa=true) ⟨xs,choices,ad⟩

private theorem case_0_4 : ¬possible 15 184 (known 13) (family 15 12 4 0 4) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 0 4) 1 0x8aa=true) ⟨xs,choices,ad⟩

private theorem case_0_5 : ¬possible 15 184 (known 13) (family 15 12 4 0 5) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 0 5) 13 0x8aa04550c080115408aa045506118606c30291c0b0215c100e0855=true) ⟨xs,choices,ad⟩

private theorem case_0_6 : ¬possible 15 184 (known 13) (family 15 12 4 0 6) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 0 6) 32 0x20190611c50a630171c180214c602e383004298c05c00020000100310004300a68020c23022a8a0282803340106114c02008aa1c2a0815820aa38560c298202420a80863=true)

private theorem case_0_7 : ¬possible 15 184 (known 13) (family 15 12 4 0 7) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 0 7) 30 0x10be38302019120a820a838302019000403012680100078a014b028284618120c0b8605c280618020a19c608e186104061205860c430540832821d0101608aa=true)

private theorem case_0_8 : ¬possible 15 184 (known 13) (family 15 12 4 0 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 0 8) 17 0x4826201f940182016680114038c16c2106286318021002020c2383f0839022041154080d=true) ⟨xs,choices,ad⟩

private theorem case_0_9 : ¬possible 15 184 (known 13) (family 15 12 4 0 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 0 9) 3 0x10004101e4808=true) ⟨xs,choices,ad⟩

private theorem case_0_10 : ¬possible 15 184 (known 13) (family 15 12 4 0 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 0 10) 0 0x0=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10)]
theorem checked : ∀ v∈pairs,¬possible 15 184 (known 13) (family 15 12 4 v.1 v.2) := by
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
end ArvoreDosOtimos13Parte0
