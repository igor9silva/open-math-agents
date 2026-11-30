import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte7
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_8_19 : ¬possible 25 554 (known 23) (family 25 22 4 8 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 8 19) 29 0x219d44482c04462c038a5381c904d910706052381d8c61cd1c6b80208e4240a8b1d610cb343094124314e189034298278021860a12085e022ec11b609ca=true) ⟨xs,choices,ad⟩

private theorem case_8_20 : ¬possible 25 554 (known 23) (family 25 22 4 8 20) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 8 20) 19 0x2e00823f2b80110e2027e423c211e005090277cb056605d2c499c0e871aa18bd345d822ec13c208dd=true) ⟨xs,choices,ad⟩

private theorem case_8_21 : ¬possible 25 554 (known 23) (family 25 22 4 8 21) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 8 21) 9 0x4946289d221ac218c5889381d822ec13f008df=true) ⟨xs,choices,ad⟩

private theorem case_8_22 : ¬possible 25 554 (known 23) (family 25 22 4 8 22) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 8 22) 3 0x1a2bcc19670d5=true) ⟨xs,choices,ad⟩

private theorem case_9_9 : ¬possible 25 554 (known 23) (family 25 22 4 9 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 9) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_9_10 : ¬possible 25 554 (known 23) (family 25 22 4 9 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 10) 4 0x10869842412260a12=true) ⟨xs,choices,ad⟩

private theorem case_9_11 : ¬possible 25 554 (known 23) (family 25 22 4 9 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 9 11) 34 0x120e250485c012e008001409013847200a520d850d3186d1c364d1c858bc047e043e831f04903307e88460524429010888904782250210d307eac03c11e009092c910234812540a12=true)

private theorem case_9_12 : ¬possible 25 554 (known 23) (family 25 22 4 9 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 9 12) 65 0x10cb0011ae0052054982144352e004219658782c749a3c872023918580618428a27420dc346ca002cc12e58bc5806923f0823c59222c808a488826e4136089284478c1b608ec5807823b5601e4106188502508c1cc40ee0894183f4225040dd08942c03441a6210d146c823e081ae092a5807823c012440944109d823ac21a410d3048e8234812820a12=true)

private theorem case_9_13 : ¬possible 25 554 (known 23) (family 25 22 4 9 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 13) 88 0xca888490320a800f5805844996018111b208a045082274b00f58060a358321c28ef5806824dd601eb010280602345601c48aa580788428421808ed0c791206831a620d5104a8434841c630c608690233cc04240850c8302500929c214308a02c034c04810ce243b121ec1278b00b10538434811ce18dd106c86494e03a20c30475ac034223c20d95806882acb02a28ca085d0434d601cb00c5806824f82254113f147b9403c21d808e8089704388420208e4108782560142408d2=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(8,19),(8,20),(8,21),(8,22),(9,9),(9,10),(9,11),(9,12),(9,13)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_8_19
  · exact case_8_20
  · exact case_8_21
  · exact case_8_22
  · exact case_9_9
  · exact case_9_10
  · exact case_9_11
  · exact case_9_12
  · exact case_9_13

#print axioms checked
end CortesCompactosDosOtimos23Parte7
