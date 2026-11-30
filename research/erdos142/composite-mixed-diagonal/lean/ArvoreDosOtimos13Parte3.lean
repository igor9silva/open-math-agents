import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace ArvoreDosOtimos13Parte3
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_2_9 : ¬possible 15 184 (known 13) (family 15 12 4 2 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 2 9) 74 0x10fc188d0c471a008600e200b34011406470ac20701c270c17c40cc30440c3984230204c1819140a8a0201032200c14041a008d002208008398e158700818720839081f830dc305f0c0e1801c303240271c058606c10fa38420c388a1c030e2305a0c0c120041056186f0c4708008303248091c030a020700810280c050a048804c400620009202480021029080b8a010500e101a083f82230105208aa=true) ⟨xs,choices,ad⟩

private theorem case_2_10 : ¬possible 15 184 (known 13) (family 15 12 4 2 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 2 10) 24 0xc1394018301c380b24008c08c1114207e1c2b0424460b4088c1c2b1a00860464008240090020602c4802180484070700a082b=true) ⟨xs,choices,ad⟩

private theorem case_2_11 : ¬possible 15 184 (known 13) (family 15 12 4 2 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 2 11) 3 0xc08c105a4826=true) ⟨xs,choices,ad⟩

private theorem case_2_12 : ¬possible 15 184 (known 13) (family 15 12 4 2 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 2 12) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_3_3 : ¬possible 15 184 (known 13) (family 15 12 4 3 3) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 3 3) 1 0x8aa=true) ⟨xs,choices,ad⟩

private theorem case_3_4 : ¬possible 15 184 (known 13) (family 15 12 4 3 4) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 3 4) 1 0x8aa=true) ⟨xs,choices,ad⟩

private theorem case_3_5 : ¬possible 15 184 (known 13) (family 15 12 4 3 5) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 3 5) 7 0x22a8115408aa18280e13810ae0855=true) ⟨xs,choices,ad⟩

private theorem case_3_6 : ¬possible 15 184 (known 13) (family 15 12 4 3 6) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 3 6) 169 0x8aa100498014115458140c091a0081064086404550214c305e2802180398040109a2838082198014500e20111013860d8400208aa04550e138109e300918010a064d0042020340106054106c182f082598018706040011c00800101070280604131a00810400853300304078c00a3023300182154305e28293008022a85070200210100406c400818170c1b06118109a385410168418c115438400c1b822a8c00e60101c0502090115410571c0488090500e60051c21060cc308c08352000980185056105510120a01cc00a1833101686084105018370c20860ec106408511430022a8115438400c18900f0a04840220413140ac10a62844041b060bc308c103318288419c60be18520414840e8104808390c1910120115408671421822a8115460072c030a094104c6005041004194709c284d081b1801c600c201e241c18018b00a083c30031002020ae205e0c30822a89046184618269a004500e1027041b040d020a80863=true)

private theorem case_3_7 : ¬possible 15 184 (known 13) (family 15 12 4 3 7) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 3 7) 52 0x180218018204c68013002841b45082384218158c10080642010000992060104c0838101e96020a0101814340082084303c68013003020cc60a6385618288217c1070482b28158e138608a38540419880c4107618371032021e04090085c1037080a8306a083c0832820c810e808aa=true)

def pairs : List (ℕ×ℕ) := [(2,9),(2,10),(2,11),(2,12),(3,3),(3,4),(3,5),(3,6),(3,7)]
theorem checked : ∀ v∈pairs,¬possible 15 184 (known 13) (family 15 12 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_2_9
  · exact case_2_10
  · exact case_2_11
  · exact case_2_12
  · exact case_3_3
  · exact case_3_4
  · exact case_3_5
  · exact case_3_6
  · exact case_3_7

#print axioms checked
end ArvoreDosOtimos13Parte3
