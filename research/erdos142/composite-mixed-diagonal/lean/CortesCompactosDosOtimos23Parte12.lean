import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte12
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_11_22 : ¬possible 25 554 (known 23) (family 25 22 4 11 22) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 22) 15 0x2e00481f6001844200e2950052b802242b10410b1d280a33811923b8124c0900=true)

private theorem case_12_12 : ¬possible 25 554 (known 23) (family 25 22 4 12 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 12 12) 15 0x1224c004eb8015c009c10d005230bb28391c040f05a111e58078250414240917=true)

private theorem case_12_13 : ¬possible 25 554 (known 23) (family 25 22 4 12 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 12 13) 28 0x106e18090122a583b108c144e9005228ea088c2a02d602068010014143d17002b801285520048420e1111106faa02c713258c02c498256014240917=true)

private theorem case_12_14 : ¬possible 25 554 (known 23) (family 25 22 4 12 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 12 14) 27 0x454c8184b0101069902ac226230c6108392254005240fb5c00ae005201e80290c872a034f022094520428e2648138504f088c025bc14240917=true)

private theorem case_12_15 : ¬possible 25 554 (known 23) (family 25 22 4 12 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 12 15) 32 0x18a3905a41310096b5807902ccc0a658675808845b812dc70023430800a8430cb8015c008a4c92056b012285692255102678022c29063c4712228be049e0261814240917=true)

private theorem case_12_16 : ¬possible 25 554 (known 23) (family 25 22 4 12 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 12 16) 27 0x103048126603b2c1d9619c005680295c00ae0053004902b48011a150d066409330299c040b0b61918188d84460c0d421072c3e8267414240917=true)

private theorem case_12_17 : ¬possible 25 554 (known 23) (family 25 22 4 12 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 12 17) 29 0x40aa301d960ec0058492b5c00a019d6004b8013854280581344215f1899942a8e020704b2c4a8e3d0127a40d9088c0a468223060812c44026b814240917=true)

private theorem case_12_18 : ¬possible 25 554 (known 23) (family 25 22 4 12 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 12 18) 21 0x2d18bc2e0057002985a580baa05c72682101302e8c528323e411e2c5aa002c220220d4049a8446014240917=true)

private theorem case_12_19 : ¬possible 25 554 (known 23) (family 25 22 4 12 19) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 12 19) 20 0x170a6bd7002b8014c2d2811033520a121ca58a5dcc0ba211810838e32d001628d6145f04478126e0917=true)

private theorem case_12_20 : ¬possible 25 554 (known 23) (family 25 22 4 12 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 12 20) 20 0x14d79058c005e0a02289bae0041424414c302e8846072c4317810838e32d001628d6145f0447812720917=true)

private theorem case_12_21 : ¬possible 25 554 (known 23) (family 25 22 4 12 21) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 12 21) 12 0x18047a4a26eb80140149c238f05a111e2c441c20c12760917=true)

private theorem case_12_22 : ¬possible 25 554 (known 23) (family 25 22 4 12 22) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 12 22) 10 0x62b801287a08405005248d2108c1c20c127a0917=true)

private theorem case_13_13 : ¬possible 25 554 (known 23) (family 25 22 4 13 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 13 13) 4 0xc87141c8d0667010=true) ⟨xs,choices,ad⟩

private theorem case_13_14 : ¬possible 25 554 (known 23) (family 25 22 4 13 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 13 14) 3 0x24b8320a28d6=true) ⟨xs,choices,ad⟩

private theorem case_13_15 : ¬possible 25 554 (known 23) (family 25 22 4 13 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 13 15) 3 0x24b8320a28d6=true) ⟨xs,choices,ad⟩

private theorem case_13_16 : ¬possible 25 554 (known 23) (family 25 22 4 13 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 13 16) 3 0x6438b0a428d6=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(11,22),(12,12),(12,13),(12,14),(12,15),(12,16),(12,17),(12,18),(12,19),(12,20),(12,21),(12,22),(13,13),(13,14),(13,15),(13,16)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_11_22
  · exact case_12_12
  · exact case_12_13
  · exact case_12_14
  · exact case_12_15
  · exact case_12_16
  · exact case_12_17
  · exact case_12_18
  · exact case_12_19
  · exact case_12_20
  · exact case_12_21
  · exact case_12_22
  · exact case_13_13
  · exact case_13_14
  · exact case_13_15
  · exact case_13_16

#print axioms checked
end CortesCompactosDosOtimos23Parte12
