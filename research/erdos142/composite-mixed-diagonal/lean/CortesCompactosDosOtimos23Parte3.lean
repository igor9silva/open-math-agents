import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte3
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_5_13 : ¬possible 25 554 (known 23) (family 25 22 4 5 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 5 13) 30 0x229460db147516358e13a4114580412060b03e60305804960ac323eb008205b18260822821261076924a4b1cc58ce305c021d81114113a089e824e812b00a12=true) ⟨xs,choices,ad⟩

private theorem case_5_14 : ¬possible 25 554 (known 23) (family 25 22 4 5 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 5 14) 30 0x12022b00b1c3e121d8727621553474064d032a2196b18140e01d6016a0015804821d020ea680704a80223820f0193e345a821d822a6115604460254412de0a12=true) ⟨xs,choices,ad⟩

private theorem case_5_15 : ¬possible 25 554 (known 23) (family 25 22 4 5 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 5 15) 32 0x3c23a20e0b0fa314a307f064f4311419470cb4865549080800b5413961f07232393b2c7c182c0a1d619560c46064f0d1d00876083b026181424098208b5045a412d0088e=true) ⟨xs,choices,ad⟩

private theorem case_5_16 : ¬possible 25 554 (known 23) (family 25 22 4 5 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 5 16) 28 0x1c149e08d20b2393b2c6b163e0c16e809a08b62e008f0669031343d9444452a859114050045a42336087604ce8284823021180083c041dc1120097f=true) ⟨xs,choices,ad⟩

private theorem case_5_17 : ¬possible 25 554 (known 23) (family 25 22 4 5 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 5 17) 29 0x60505c01061d8925629b104df18400d16241592c89105a0135e119b444896444536009c02c890a6c882b029af04d70465810ec1078083c8284811240996=true) ⟨xs,choices,ad⟩

private theorem case_5_18 : ¬possible 25 554 (known 23) (family 25 22 4 5 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 5 18) 14 0x52ce313d302e86170b022803808490823c10ec11ae083c82848135a0894=true) ⟨xs,choices,ad⟩

private theorem case_5_19 : ¬possible 25 554 (known 23) (family 25 22 4 5 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 5 19) 3 0xa1e8c1005877=true) ⟨xs,choices,ad⟩

private theorem case_6_8 : ¬possible 25 554 (known 23) (family 25 22 4 6 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 6 8) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_6_9 : ¬possible 25 554 (known 23) (family 25 22 4 6 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 6 9) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_6_10 : ¬possible 25 554 (known 23) (family 25 22 4 6 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 6 10) 4 0x10869842412260a12=true) ⟨xs,choices,ad⟩

private theorem case_6_11 : ¬possible 25 554 (known 23) (family 25 22 4 6 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 6 11) 28 0x10618a374515a60e61c8c8840481aea82200038815090acb8024833942c9112240c12c59103b8f16830da044e0244022201111305c0223412540a12=true)

private theorem case_6_12 : ¬possible 25 554 (known 23) (family 25 22 4 6 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 6 12) 40 0xc88182e16010485600102e00500aab0060c4b943ac7232508f204988460122e78b3208a163589064307b2449102a481dcb0092c7582280212420d9048a924b0b1f00924305b8227c111a09250892844a012820a12=true)

private theorem case_6_13 : ¬possible 25 554 (known 23) (family 25 22 4 6 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 6 13) 29 0x1156306dac028812c58f834748844560125133049818300f178b00a144d9433c327a1956189eac024b19c193c305c0223411421140049e044f412b00a12=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(5,13),(5,14),(5,15),(5,16),(5,17),(5,18),(5,19),(6,8),(6,9),(6,10),(6,11),(6,12),(6,13)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_5_13
  · exact case_5_14
  · exact case_5_15
  · exact case_5_16
  · exact case_5_17
  · exact case_5_18
  · exact case_5_19
  · exact case_6_8
  · exact case_6_9
  · exact case_6_10
  · exact case_6_11
  · exact case_6_12
  · exact case_6_13

#print axioms checked
end CortesCompactosDosOtimos23Parte3
