import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte4
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_6_14 : ¬possible 25 554 (known 23) (family 25 22 4 6 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 6 14) 26 0x4230490a58052e004114a212558049212d00dcb00a580482540e16e296e0ca8825dc42a6212710aa822341146115308ab0254c12de0a12=true) ⟨xs,choices,ad⟩

private theorem case_6_15 : ¬possible 25 554 (known 23) (family 25 22 4 6 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 6 15) 33 0x500c2c3e9c23862943966307f02598327a18a10ca3865b032aa088028262c03110c8804534019a04d4084096904538423832a868e808468223422d8116d04c30284812d408a5=true) ⟨xs,choices,ad⟩

private theorem case_6_16 : ¬possible 25 554 (known 23) (family 25 22 4 6 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 6 16) 27 0x22097002b00e04548854c1352a00a5807822ac5244196f0c4688180411c58be10aa886044306088d0847842382302118204ce82848114e0981=true) ⟨xs,choices,ad⟩

private theorem case_6_17 : ¬possible 25 554 (known 23) (family 25 22 4 6 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 6 17) 49 0x48185805ac028e066088258072e0081102b00d04cb1c334333419a214d20a660533c29b0242b100408034088258092e0057004088a2018822acb182119b18ae8c5e8b1ce118208cc9052cc1ee295b08c50a678535e40f904dd026b8211e088d084802848133008a9=true) ⟨xs,choices,ad⟩

private theorem case_6_18 : ¬possible 25 554 (known 23) (family 25 22 4 6 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 6 18) 27 0x121588020401a5c010471d700221862c3b921581104600b30339e03c135a11ae1c518c2901114403104e3846bc21261092044682848115609af=true) ⟨xs,choices,ad⟩

private theorem case_6_19 : ¬possible 25 554 (known 23) (family 25 22 4 6 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 6 19) 13 0x297b3069200a4b0f0605d2423901c4412028a7084902234115a09c6=true) ⟨xs,choices,ad⟩

private theorem case_6_20 : ¬possible 25 554 (known 23) (family 25 22 4 6 20) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 6 20) 3 0x8248a12610ad=true) ⟨xs,choices,ad⟩

private theorem case_7_8 : ¬possible 25 554 (known 23) (family 25 22 4 7 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 7 8) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_7_9 : ¬possible 25 554 (known 23) (family 25 22 4 7 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 7 9) 1 0xa12=true) ⟨xs,choices,ad⟩

private theorem case_7_10 : ¬possible 25 554 (known 23) (family 25 22 4 7 10) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 7 10) 4 0x10869842412260a12=true) ⟨xs,choices,ad⟩

private theorem case_7_11 : ¬possible 25 554 (known 23) (family 25 22 4 7 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 7 11) 45 0x18e110709833d1122000824202e00920d828ea405488404d19a411c30678832481ae310a08532c02c31f458ea2c698a32881ae40ee108c2c021700420c74427ac020621410a25805863e8b1d458d318288228860ee08b318700229012540a12=true)

private theorem case_7_12 : ¬possible 25 554 (known 23) (family 25 22 4 7 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 7 12) 72 0x288994358c17040d714580a358c17028af0c791833c608a48920c54883796018b00a1475022d0826c112914668a2b0123628dd1431ac025601430ad580592348224a10a6045d0248c515a28cd048a944cd700280292049844040042b801103c0e464e020886b58042c028123240df30738c484328059172c801041c41f2213b0852822e0124c10a408938a36812541128146c8229012820a12=true)

def pairs : List (ℕ×ℕ) := [(6,14),(6,15),(6,16),(6,17),(6,18),(6,19),(6,20),(7,8),(7,9),(7,10),(7,11),(7,12)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_6_14
  · exact case_6_15
  · exact case_6_16
  · exact case_6_17
  · exact case_6_18
  · exact case_6_19
  · exact case_6_20
  · exact case_7_8
  · exact case_7_9
  · exact case_7_10
  · exact case_7_11
  · exact case_7_12

#print axioms checked
end CortesCompactosDosOtimos23Parte4
