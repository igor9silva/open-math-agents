import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace ArvoreDosOtimos13Parte11
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_7_9 : ¬possible 15 184 (known 13) (family 15 12 4 7 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 7 9) 217 0x305e1c180218c50e21065142f8217850be285f082f1802c9064205e0c380a1bc10bc384b103f0217840c238300c460423030da600b2419081f4c01648320c3f84234c014105f103e98030c014106530060217860c430623005180309064382820230c10070883047043610084b01618600c380c0cc706c184630058a1882118188d04488217810ea2855043e9802c6088204630050417cc018185e30058e11040a438443005980305078480f2c058e0c0c014600c0830821c020fe085e08328e1107060600a3005821e0c012384930060617c7044500c1810100c430fe087d0c289000830be18700c46042301128088e082a10004d002085e24191802c10ea303a10290419470446009101f1802cc018088f14161206010bc105f0c37821787096207d082a1a004a030581a200414098c018185e0c378218c10f00890042f0e11060c2600a30060218cc014106e103e8224c30be28540c4616020807e207f280618028901c001a083f90004d002088f0c41861789064600b082f821b810fa085e24191000420a8600b042f0e0548002580b0c3e8e0c0311a50153400881487094205f0437081fc10bc384a20008614cc016502c2024140b08060600c043c0611830c43830044a86238111808aa=true)

private theorem case_7_10 : ¬possible 15 184 (known 13) (family 15 12 4 7 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 7 10) 59 0xc0cc803e08631c0a1206020a8286f0c470622830ec105424190426c90205805000d8622830f4207e103f8217850aa08a308291602c509a1086340086114800228400c3d881fc311c105424190614cb002680104318e050903010880452821d410da105414279000430a6085e1c179205c10bc2045043c0611830be3830=true)

private theorem case_7_11 : ¬possible 15 184 (known 13) (family 15 12 4 7 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 7 11) 30 0x505a580b103f920407050001c044d0622820a8680114169602c20e61099082a061148002283b142f920388062483218200c11c10bc38301c1e8417c10dc08aa=true)

private theorem case_7_12 : ¬possible 15 184 (known 13) (family 15 12 4 7 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 7 12) 17 0x58121c140007420a8680130049602c10e8305e182f821787060085e24190e0f420c20870=true)

private theorem case_8_8 : ¬possible 15 184 (known 13) (family 15 12 4 8 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 8 8) 4 0x4360c0bc802e480b=true) ⟨xs,choices,ad⟩

private theorem case_8_9 : ¬possible 15 184 (known 13) (family 15 12 4 8 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 8 9) 3 0x21b0802e4802=true) ⟨xs,choices,ad⟩

private theorem case_8_10 : ¬possible 15 184 (known 13) (family 15 12 4 8 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 8 10) 3 0x21b0802e4802=true) ⟨xs,choices,ad⟩

private theorem case_8_11 : ¬possible 15 184 (known 13) (family 15 12 4 8 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 8 11) 3 0x21b0802e4802=true) ⟨xs,choices,ad⟩

private theorem case_8_12 : ¬possible 15 184 (known 13) (family 15 12 4 8 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 8 12) 3 0x21b0802e480b=true) ⟨xs,choices,ad⟩

private theorem case_9_9 : ¬possible 15 184 (known 13) (family 15 12 4 9 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 9 9) 0 0x0=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(7,9),(7,10),(7,11),(7,12),(8,8),(8,9),(8,10),(8,11),(8,12),(9,9)]
theorem checked : ∀ v∈pairs,¬possible 15 184 (known 13) (family 15 12 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_7_9
  · exact case_7_10
  · exact case_7_11
  · exact case_7_12
  · exact case_8_8
  · exact case_8_9
  · exact case_8_10
  · exact case_8_11
  · exact case_8_12
  · exact case_9_9

#print axioms checked
end ArvoreDosOtimos13Parte11
