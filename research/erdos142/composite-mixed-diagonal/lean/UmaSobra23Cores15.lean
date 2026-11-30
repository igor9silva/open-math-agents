import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra23Cores15
private theorem case_0 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 0 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 0 13) 2 0x127a0000=true)

private theorem case_1 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 1 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 1 13) 2 0x127a0000=true)

private theorem case_2 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 2 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 2 13) 2 0x127a0000=true)

private theorem case_3 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 3 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 3 13) 2 0x127a0000=true)

private theorem case_4 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 4 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 4 13) 2 0x127a0000=true)

private theorem case_5 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 5 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 5 13) 2 0x127a0000=true)

private theorem case_6 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 6 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 6 13) 2 0x127a0000=true)

private theorem case_7 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 7 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 7 13) 2 0x127e0000=true)

private theorem case_8 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 8 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 8 13) 3 0xa38812880000=true)

private theorem case_9 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 9 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 9 13) 5 0x28df1469823e412880000=true)

private theorem case_10 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 10 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 10 13) 8 0x28358a34c51be603904748244812880000=true)

private theorem case_11 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 11 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 11 13) 7 0x1c004812448820480024ac12880000=true)

private theorem case_12 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 12 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 12 13) 7 0x451b628d3301d8245c12880000=true)

private theorem case_13 : ¬possible 25 349 (guardLists 23 15 348) (family 25 13 24 13 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 349 (guardLists 23 15 348) (family 25 13 24 13 13) 3 0xa36c125c0000=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 348)
    (hit : Erdos142MissingSites.hits 25 348 H) (size : H.card=14) : H⊆column 23 15 := by
  apply forced_last (R:=13) (w:=24) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
  intro a bound
  interval_cases a
  · exact case_0
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13

theorem mixed : w₂ 25 15=349 :=
  close_one_surplus (p:=23) (c:=15) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra23Cores15
end Erdos142NearDiagonal
