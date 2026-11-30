import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra23Cores19
private theorem case_0 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 0 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 0 17) 0 0x0=true)

private theorem case_1 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 1 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 1 17) 0 0x0=true)

private theorem case_2 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 2 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 2 17) 0 0x0=true)

private theorem case_3 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 3 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 3 17) 2 0x42a80000=true)

private theorem case_4 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 4 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 4 17) 2 0x133c0000=true)

private theorem case_5 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 5 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 5 17) 2 0x133c0000=true)

private theorem case_6 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 6 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 6 17) 2 0x133c0000=true)

private theorem case_7 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 7 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 7 17) 2 0x133c0000=true)

private theorem case_8 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 8 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 8 17) 2 0x133c0000=true)

private theorem case_9 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 9 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 9 17) 2 0x133c0000=true)

private theorem case_10 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 10 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 10 17) 2 0x13400000=true)

private theorem case_11 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 11 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 11 17) 8 0x4d01e07c41aa40a90480024a8133e0000=true)

private theorem case_12 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 12 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 12 17) 11 0x4621c507920498c374520658ac049e0245c13400000=true)

private theorem case_13 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 13 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 13 17) 4 0x107c1a098e0040000=true)

private theorem case_14 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 14 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 14 17) 0 0x0=true)

private theorem case_15 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 15 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 15 17) 0 0x0=true)

private theorem case_16 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 16 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 16 17) 0 0x0=true)

private theorem case_17 : ¬possible 25 441 (guardLists 23 19 440) (family 25 17 16 17 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 441 (guardLists 23 19 440) (family 25 17 16 17 17) 0 0x0=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 440)
    (hit : Erdos142MissingSites.hits 25 440 H) (size : H.card=18) : H⊆column 23 19 := by
  apply forced_last (R:=17) (w:=16) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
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
  · exact case_16
  · exact case_17

theorem mixed : w₂ 25 19=441 :=
  close_one_surplus (p:=23) (c:=19) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra23Cores19
end Erdos142NearDiagonal
