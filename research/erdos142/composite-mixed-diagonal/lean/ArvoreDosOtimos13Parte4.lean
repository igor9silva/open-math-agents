import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace ArvoreDosOtimos13Parte4
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_3_8 : ¬possible 15 184 (known 13) (family 15 12 4 3 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 3 8) 94 0x10de20551823821b030dc205f182a0a1b410d810732c0a0e0181048581d04360e018503e4810180b8e06810680833182d90118509c384e0c39841fcc00e18261c0f12078708e186308328619c4096187a20158809410d8086b0c338e0a4800260071c0190018c00e680224130816430b04029142e060c8106c1863041a86164508408711040021c810d8204b30048c090a018204b101188008700a200410381207cc00e480918088a010800c282c10120e058106610250442860bc406c083c0839020c8110208aa=true) ⟨xs,choices,ad⟩

private theorem case_3_9 : ¬possible 15 184 (known 13) (family 15 12 4 3 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 3 9) 107 0x41f460b6207f182e82254401608261037861bca0181814340084208311a287204470609c808c400828130e0d820e8306218109200810fa188c300302098d0043803041002098c00c6005103f82098d002088110400225010f818650c3f84234c00e6801300304068c010305e180b022506010600834010e00c5010385208470a1c430ea482a0c3906194311420700c370a18070a0305a102f821f430de187e142786230302868010c1a021f8900218280c1a86198809008920c138c110311c1081181112008703e201e2001840ac900e402220058e024600c2807081382230106c08aa=true) ⟨xs,choices,ad⟩

private theorem case_3_10 : ¬possible 15 184 (known 13) (family 15 12 4 3 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 3 10) 70 0x20541091200308030d00420800c4508200211a188e200308030d004108014348c05c702638422816120a860b620800c46022701154580828030e014404e181430038405cd002101c300480078111808261c031a008805c38430c4682240114a108c20020407070403850041c92024600a08260c0d0803430381818280104060206c202710010e02c700a200228010604820520838=true)

private theorem case_3_11 : ¬possible 15 184 (known 13) (family 15 12 4 3 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 3 11) 13 0x3062103a160189020302c0c070a01c70283018084d822a82056083a=true) ⟨xs,choices,ad⟩

private theorem case_3_12 : ¬possible 15 184 (known 13) (family 15 12 4 3 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 3 12) 3 0xe0c0906a083c=true) ⟨xs,choices,ad⟩

private theorem case_4_4 : ¬possible 15 184 (known 13) (family 15 12 4 4 4) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 4 4) 1 0x8aa=true) ⟨xs,choices,ad⟩

private theorem case_4_5 : ¬possible 15 184 (known 13) (family 15 12 4 4 5) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 4 5) 10 0x115408aa045514030206e0835201e0211870aa0856=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(3,8),(3,9),(3,10),(3,11),(3,12),(4,4),(4,5)]
theorem checked : ∀ v∈pairs,¬possible 15 184 (known 13) (family 15 12 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_3_8
  · exact case_3_9
  · exact case_3_10
  · exact case_3_11
  · exact case_3_12
  · exact case_4_4
  · exact case_4_5

#print axioms checked
end ArvoreDosOtimos13Parte4
