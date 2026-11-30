import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos31Parte1
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_8_17 : ¬possible 33 994 (known 31) (family 33 30 4 8 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 8 17) 16 0x20a802848c208482a3c14023c81430091e7806048b02452f00b05120293017840a48=true) ⟨xs,choices,ad⟩

private theorem case_8_18 : ¬possible 33 994 (known 31) (family 33 30 4 8 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 8 18) 7 0x2014011e4091e7806bc03014860a67=true) ⟨xs,choices,ad⟩

private theorem case_8_19 : ¬possible 33 994 (known 31) (family 33 30 4 8 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 8 19) 7 0x433de01ef00d780702a1814c4091b=true) ⟨xs,choices,ad⟩

private theorem case_8_20 : ¬possible 33 994 (known 31) (family 33 30 4 8 20) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 8 20) 12 0xd5702ad5e01c08fb087e843f017841281094202a941502091d=true) ⟨xs,choices,ad⟩

private theorem case_8_21 : ¬possible 33 994 (known 31) (family 33 30 4 8 21) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 8 21) 20 0x541d023a5e01ed87a7807a464c94900ad4780702a71526c10fd087e04a98254608fb056402f08123e0aa0=true) ⟨xs,choices,ad⟩

private theorem case_9_17 : ¬possible 33 994 (known 31) (family 33 30 4 9 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 9 17) 19 0x145f01448617e3cbe9e538913040e37807bc034f29ef00c049b02468144c122c09148293017840a48=true) ⟨xs,choices,ad⟩

private theorem case_9_18 : ¬possible 33 994 (known 31) (family 33 30 4 9 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 9 18) 14 0x1280f00f05210c3f4a1bef00f780604924248c0a6b78070291417840a67=true) ⟨xs,choices,ad⟩

private theorem case_9_19 : ¬possible 33 994 (known 31) (family 33 30 4 9 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 9 19) 10 0x1b0f2f00c78073c03421f2211d088d3c03c14c80a86=true) ⟨xs,choices,ad⟩

private theorem case_9_20 : ¬possible 33 994 (known 31) (family 33 30 4 9 20) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 9 20) 7 0x246c127a211a088dbc040154a0a83=true) ⟨xs,choices,ad⟩

private theorem case_9_21 : ¬possible 33 994 (known 31) (family 33 30 4 9 21) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 9 21) 8 0x201c02429e0220ac805e102468127c0aa2=true) ⟨xs,choices,ad⟩

private theorem case_9_22 : ¬possible 33 994 (known 31) (family 33 30 4 9 22) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 9 22) 16 0x5753e005527e90743c1702431e0260ae705e104b0c2584111a088e8246815820940=true) ⟨xs,choices,ad⟩

private theorem case_10_17 : ¬possible 33 994 (known 31) (family 33 30 4 10 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 10 17) 30 0x927a41407807a6025204ca03c20471e0b9e018424329203c034143cb03e5c5f9e4ec539a421924d482851e020096204aa828a024581229049c8293017840a48=true) ⟨xs,choices,ad⟩

private theorem case_10_18 : ¬possible 33 994 (known 31) (family 33 30 4 10 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 10 18) 16 0x7806bc039e01e0a3d10fc828cde020096204ab8291c14d612490925024e417840a67=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(8,17),(8,18),(8,19),(8,20),(8,21),(9,17),(9,18),(9,19),(9,20),(9,21),(9,22),(10,17),(10,18)]
theorem checked : ∀ v∈pairs,¬possible 33 994 (known 31) (family 33 30 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_8_17
  · exact case_8_18
  · exact case_8_19
  · exact case_8_20
  · exact case_8_21
  · exact case_9_17
  · exact case_9_18
  · exact case_9_19
  · exact case_9_20
  · exact case_9_21
  · exact case_9_22
  · exact case_10_17
  · exact case_10_18

#print axioms checked
end CortesCompactosDosOtimos31Parte1
