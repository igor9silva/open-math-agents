import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra23Cores17
private theorem case_0 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 0 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 0 15) 0 0x0=true)

private theorem case_1 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 1 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 1 15) 2 0x521a0000=true)

private theorem case_2 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 2 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 2 15) 2 0x12c60000=true)

private theorem case_3 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 3 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 3 15) 2 0x12e20000=true)

private theorem case_4 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 4 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 4 15) 2 0x12e20000=true)

private theorem case_5 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 5 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 5 15) 2 0x12e20000=true)

private theorem case_6 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 6 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 6 15) 2 0x12e20000=true)

private theorem case_7 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 7 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 7 15) 2 0x12e20000=true)

private theorem case_8 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 8 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 8 15) 2 0x12e20000=true)

private theorem case_9 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 9 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 9 15) 2 0x12e20000=true)

private theorem case_10 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 10 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 10 15) 9 0x587c2c38063744184685104748243812e40000=true)

private theorem case_11 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 11 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 11 15) 9 0x191b10778c2b8d0a4685004938240012e40000=true)

private theorem case_12 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 12 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 12 15) 12 0x922b0d068191b186e8a380615c112804a00245c12e40000=true)

private theorem case_13 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 13 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 13 15) 4 0x1078024b8e0040000=true)

private theorem case_14 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 14 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 14 15) 0 0x0=true)

private theorem case_15 : ¬possible 25 395 (guardLists 23 17 394) (family 25 15 20 15 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 395 (guardLists 23 17 394) (family 25 15 20 15 15) 0 0x0=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 394)
    (hit : Erdos142MissingSites.hits 25 394 H) (size : H.card=16) : H⊆column 23 17 := by
  apply forced_last (R:=15) (w:=20) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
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
  · exact case_14
  · exact case_15

theorem mixed : w₂ 25 17=395 :=
  close_one_surplus (p:=23) (c:=17) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra23Cores17
end Erdos142NearDiagonal
