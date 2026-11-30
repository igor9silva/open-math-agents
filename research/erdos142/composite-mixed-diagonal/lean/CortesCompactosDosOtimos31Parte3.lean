import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos31Parte3
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_11_24 : ¬possible 33 994 (known 31) (family 33 30 4 11 24) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 11 24) 23 0x6cb1f002f01605809e08d02141ae340261e08432b088e35c120253de0300b25098184c101784115e08b08256013040b03=true) ⟨xs,choices,ad⟩

private theorem case_12_17 : ¬possible 33 994 (known 31) (family 33 30 4 12 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 12 17) 29 0xf00e18e502849e020415030821038c1332782e78061090de01e0a220914867ac1424f0107807bc051e0260a2304d20264c1458122c052602f0812ee0a48=true) ⟨xs,choices,ad⟩

private theorem case_12_18 : ¬possible 33 994 (known 31) (family 33 30 4 12 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 12 18) 29 0xf0127808829204490f0100914bc0408204780d68472e2b4431cf00e11023c049e020f01104d2025d4818811771105026541496124b053582f0814ce0977=true) ⟨xs,choices,ad⟩

private theorem case_12_19 : ¬possible 33 994 (known 31) (family 33 30 4 12 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 12 19) 23 0x3c049e0260a671133bc044134cf00f7809bc059e02a11a311118266022f0222904cb829a815141177093502f08150c0977=true) ⟨xs,choices,ad⟩

private theorem case_12_20 : ¬possible 33 994 (known 31) (family 33 30 4 12 20) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 12 20) 16 0x193a04a201504f012780abc04c1348128a054484a241332117908bc02aa417840977=true) ⟨xs,choices,ad⟩

private theorem case_12_21 : ¬possible 33 994 (known 31) (family 33 30 4 12 21) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 12 21) 8 0x1cd0826b5e0260ac8780a0266c17840977=true) ⟨xs,choices,ad⟩

private theorem case_12_22 : ¬possible 33 994 (known 31) (family 33 30 4 12 22) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 12 22) 8 0x573bc0581784117b08be3c054133a0977=true) ⟨xs,choices,ad⟩

private theorem case_12_23 : ¬possible 33 994 (known 31) (family 33 30 4 12 23) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 12 23) 10 0x734209ad780a82c181784117b08be3c058133e0977=true) ⟨xs,choices,ad⟩

private theorem case_12_24 : ¬possible 33 994 (known 31) (family 33 30 4 12 24) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 12 24) 18 0xf00cf018780baa12cb2a8415610ac0466d02140977059284c141784117b08be02c1413420978=true) ⟨xs,choices,ad⟩

private theorem case_12_25 : ¬possible 33 994 (known 31) (family 33 30 4 12 25) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 33 994 (family 33 30 4 12 25) 29 0xc8bb44bfba05cc1b61969780c82c8826461b04288c865fc81bac01704b9026a9122aa84b1c7f885602336810a05a204c9022f6117c05e102c9012ee09a3=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(11,24),(12,17),(12,18),(12,19),(12,20),(12,21),(12,22),(12,23),(12,24),(12,25)]
theorem checked : ∀ v∈pairs,¬possible 33 994 (known 31) (family 33 30 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_11_24
  · exact case_12_17
  · exact case_12_18
  · exact case_12_19
  · exact case_12_20
  · exact case_12_21
  · exact case_12_22
  · exact case_12_23
  · exact case_12_24
  · exact case_12_25

#print axioms checked
end CortesCompactosDosOtimos31Parte3
