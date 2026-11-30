import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte2
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_4_11 : ¬possible 25 554 (known 23) (family 25 22 4 4 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 4 11) 21 0x7017242592074000ab8023017280d450d438661c8c8240460d050aa305c202785216212508888242812540a12=true)

private theorem case_4_12 : ¬possible 25 554 (known 23) (family 25 22 4 4 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 4 12) 37 0x4892305c0a0b8b090282e000f2e0055064a04a10368e46430d221011433162f8b1ac491120081811ce086983958028a1b070d04066108c1429471285893305b8c4e810e2112508920248412820a12=true)

private theorem case_4_13 : ¬possible 25 554 (known 23) (family 25 22 4 4 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 4 13) 32 0x8a51836c505e185b14112a02d0082386a289d1a2d460d860db3847200a5401480294c00ac01870d2191f203386544424840963454982e022740873089e824e012b00a12=true) ⟨xs,choices,ad⟩

private theorem case_4_14 : ¬possible 25 554 (known 23) (family 25 22 4 4 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 4 14) 59 0x200cce072393b20a4183f432d080421c9d2804832a260e6385a921b410ee185c0c9c1a2d420aa105608208610c501c28033c17200cc72764148307e865a09080282814072c02cd16a2814043c2609872764148307eae00832d050ed209cac024a01e105e58059a2d410c42811042a0454c22a0096f0509025ac129e0875=true) ⟨xs,choices,ad⟩

private theorem case_4_15 : ¬possible 25 554 (known 23) (family 25 22 4 4 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 4 15) 35 0x2e009501a882c082aa8048f08e486a2c6b0c1c0e14478860c9c065a432aa282f082f1a0cd404a784610398a1c4723268b53867143ac30ea29263474026181424116a08b48260812cc0877=true) ⟨xs,choices,ad⟩

private theorem case_4_16 : ¬possible 25 554 (known 23) (family 25 22 4 4 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 4 16) 36 0x1c9d123d9700260b958031e2e8b08c701c18240c10c10f6213b342c0c090c00e503134048811c5020b80204d2ac02810a8085e1c038218820c6105e14178c4302302099d0509045f810f2097d=true) ⟨xs,choices,ad⟩

private theorem case_4_17 : ¬possible 25 554 (known 23) (family 25 22 4 4 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 4 17) 21 0x7804102d100b8b0d210441c03845f891c450d634389c0e420b84026241f84118805e583b3015826b814240878=true) ⟨xs,choices,ad⟩

private theorem case_4_18 : ¬possible 25 554 (known 23) (family 25 22 4 4 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 4 18) 3 0x61ccb0d22077=true) ⟨xs,choices,ad⟩

private theorem case_5_8 : ¬possible 25 554 (known 23) (family 25 22 4 5 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 5 8) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_5_9 : ¬possible 25 554 (known 23) (family 25 22 4 5 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 5 9) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_5_10 : ¬possible 25 554 (known 23) (family 25 22 4 5 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 5 10) 4 0x10869842412260a12=true) ⟨xs,choices,ad⟩

private theorem case_5_11 : ¬possible 25 554 (known 23) (family 25 22 4 5 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 5 11) 19 0x26184000c38055c01280d470fa21181c8c881dc50f830da2c59103b82250212504860444412540a12=true)

private theorem case_5_12 : ¬possible 25 554 (known 23) (family 25 22 4 5 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 5 12) 31 0x1833d30c4001f302eae0054094b00828758e4644230407c048b9e2cca02698392c3b942a8521e58d6580412300d1d658ab305c021d81110112508920248c12820a12=true)

def pairs : List (ℕ×ℕ) := [(4,11),(4,12),(4,13),(4,14),(4,15),(4,16),(4,17),(4,18),(5,8),(5,9),(5,10),(5,11),(5,12)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_4_11
  · exact case_4_12
  · exact case_4_13
  · exact case_4_14
  · exact case_4_15
  · exact case_4_16
  · exact case_4_17
  · exact case_4_18
  · exact case_5_8
  · exact case_5_9
  · exact case_5_10
  · exact case_5_11
  · exact case_5_12

#print axioms checked
end CortesCompactosDosOtimos23Parte2
