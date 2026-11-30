import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte1
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_2_13 : ¬possible 25 554 (known 23) (family 25 22 4 2 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 2 13) 30 0x105ab8015c011601d7002102a08022e0084054b0073001982a910f25910384e9228ca2740959289c8211c910e113a0c8f9a138227a095805090255012680845=true) ⟨xs,choices,ad⟩

private theorem case_2_14 : ¬possible 25 554 (known 23) (family 25 22 4 2 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 2 14) 25 0x40055c009a00d7004b008287a0e4ec308a401c18141e0b840200849306d96318f11038c30c9a9a13412de0a1208a8025ac12960847=true) ⟨xs,choices,ad⟩

private theorem case_2_15 : ¬possible 25 554 (known 23) (family 25 22 4 2 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 2 15) 12 0x181a9a0cca1e8117e10b2182785242290908b18260812c40849=true) ⟨xs,choices,ad⟩

private theorem case_2_16 : ¬possible 25 554 (known 23) (family 25 22 4 2 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 2 16) 3 0x84ecd0e248d2=true) ⟨xs,choices,ad⟩

private theorem case_3_8 : ¬possible 25 554 (known 23) (family 25 22 4 3 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 3 8) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_3_9 : ¬possible 25 554 (known 23) (family 25 22 4 3 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 3 9) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_3_10 : ¬possible 25 554 (known 23) (family 25 22 4 3 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 3 10) 4 0x147b9842412260a12=true) ⟨xs,choices,ad⟩

private theorem case_3_11 : ¬possible 25 554 (known 23) (family 25 22 4 3 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 3 11) 21 0x780a540e120740008b8024c04a807850a6391904808815460a250aa20548c3685216212108888242012540a12=true)

private theorem case_3_12 : ¬possible 25 554 (known 23) (family 25 22 4 3 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 3 12) 37 0xb0065c00ac0146048b00558030c0488020481f3000ac0148020001d1809143d1005238055c00ac018606a0849201782170b1ac40fb048c962f0c1fa78b41c9c8c4e8224a085a08920247c12820a12=true)

private theorem case_3_13 : ¬possible 25 554 (known 23) (family 25 22 4 3 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 3 13) 35 0xe4ecc16e580708230608c1068b80108221800c30463037240c2e004f02a102a5c00ac020c0064031042f103ecb0ec60aa383912484126260b820a7844e8227a095805090217012a80936=true) ⟨xs,choices,ad⟩

private theorem case_3_14 : ¬possible 25 554 (known 23) (family 25 22 4 3 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 3 14) 30 0xb0ec58be10aaae0057004b8025804880417002184508221800c2046b00908231806cb05608602c631836cf11070d020570454c12de0a1208a8025ac129a085e=true) ⟨xs,choices,ad⟩

private theorem case_3_15 : ¬possible 25 554 (known 23) (family 25 22 4 3 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 3 15) 20 0x300f2e008f004b801181a8851010c458d62c5f1e28471b819513439826181424116a08b28260812c80860=true) ⟨xs,choices,ad⟩

private theorem case_3_16 : ¬possible 25 554 (known 23) (family 25 22 4 3 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 3 16) 12 0x1c2896140727660db2c7c1043c22ca213804cc845f812f60862=true) ⟨xs,choices,ad⟩

private theorem case_3_17 : ¬possible 25 554 (known 23) (family 25 22 4 3 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 3 17) 3 0x816870a20863=true) ⟨xs,choices,ad⟩

private theorem case_4_8 : ¬possible 25 554 (known 23) (family 25 22 4 4 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 4 8) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_4_9 : ¬possible 25 554 (known 23) (family 25 22 4 4 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 4 9) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_4_10 : ¬possible 25 554 (known 23) (family 25 22 4 4 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 4 10) 4 0x147b9842412260a12=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(2,13),(2,14),(2,15),(2,16),(3,8),(3,9),(3,10),(3,11),(3,12),(3,13),(3,14),(3,15),(3,16),(3,17),(4,8),(4,9),(4,10)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_2_13
  · exact case_2_14
  · exact case_2_15
  · exact case_2_16
  · exact case_3_8
  · exact case_3_9
  · exact case_3_10
  · exact case_3_11
  · exact case_3_12
  · exact case_3_13
  · exact case_3_14
  · exact case_3_15
  · exact case_3_16
  · exact case_3_17
  · exact case_4_8
  · exact case_4_9
  · exact case_4_10

#print axioms checked
end CortesCompactosDosOtimos23Parte1
