import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos31Parte0
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_4_17 : ¬possible 33 994 (known 31) (family 33 30 4 4 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 4 17) 28 0x18283c020f08a78062812aa06010f0f8012427821fc113a31ca0d109062971c60a1658599a828d42ca9320916048a41498a8b005e10226c14380a48=true) ⟨xs,choices,ad⟩

private theorem case_5_17 : ¬possible 33 994 (known 31) (family 33 30 4 5 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 5 17) 21 0x485d3c399229102c85025104b8c28131dc49a9050a2060c8486f0082920048b0245208ba052602f08143c0a48=true) ⟨xs,choices,ad⟩

private theorem case_5_18 : ¬possible 33 994 (known 31) (family 33 30 4 5 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 5 18) 24 0x2805a02044132f8014019822f951c429eb40aa9c39482c28183084f18408113c5a5f2d2f04924248c0a6b05e10299c147a08bc=true) ⟨xs,choices,ad⟩

private theorem case_6_17 : ¬possible 33 994 (known 31) (family 33 30 4 6 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 6 17) 22 0x7184f00a18e50a7a48382815578051a30d61d889aa4cb92658103264a422121848b024520a4c05e13c02414400a48=true) ⟨xs,choices,ad⟩

private theorem case_6_18 : ¬possible 33 994 (known 31) (family 33 30 4 6 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 6 18) 17 0x524240c1bc02c1170f00978052a451020a5260045e84924248c0a6b05e10236c14ce0a3f=true) ⟨xs,choices,ad⟩

private theorem case_6_19 : ¬possible 33 994 (known 31) (family 33 30 4 6 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 6 19) 27 0x3c025e014b8405c10bc03011be18bd40e81077c54b8812438db8296551ea98f3085f2e3e171f808bd085e82a2817841264092f82a1814bc08dd=true) ⟨xs,choices,ad⟩

private theorem case_7_17 : ¬possible 33 994 (known 31) (family 33 30 4 7 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 7 17) 16 0xcfd905a0142698093c14bc03c21aef00c2121848b024520a4c05e13c02814440a48=true) ⟨xs,choices,ad⟩

private theorem case_7_18 : ¬possible 33 994 (known 31) (family 33 30 4 7 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 7 18) 7 0xc1f0805208da7805bc03014820a67=true) ⟨xs,choices,ad⟩

private theorem case_7_19 : ¬possible 33 994 (known 31) (family 33 30 4 7 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 7 19) 18 0xa4f04286182810039e01af00d780702355e01808dc086e02a2817841264093082a1814c008fc=true) ⟨xs,choices,ad⟩

private theorem case_7_20 : ¬possible 33 994 (known 31) (family 33 30 4 7 20) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 7 20) 21 0xa87b4c5f0e39cd2d699144c9d9e7f81566f010046d3c030155208dc086e0437417841281094202a9414fe08fe=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(4,17),(5,17),(5,18),(6,17),(6,18),(6,19),(7,17),(7,18),(7,19),(7,20)]
theorem checked : ∀ v∈pairs,¬possible 33 994 (known 31) (family 33 30 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_4_17
  · exact case_5_17
  · exact case_5_18
  · exact case_6_17
  · exact case_6_18
  · exact case_6_19
  · exact case_7_17
  · exact case_7_18
  · exact case_7_19
  · exact case_7_20

#print axioms checked
end CortesCompactosDosOtimos31Parte0
