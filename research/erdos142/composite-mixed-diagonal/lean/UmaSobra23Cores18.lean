import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra23Cores18
private theorem case_0 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 0 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 0 16) 0 0x0=true)

private theorem case_1 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 1 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 1 16) 0 0x0=true)

private theorem case_2 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 2 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 2 16) 2 0x13080000=true)

private theorem case_3 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 3 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 3 16) 2 0x13080000=true)

private theorem case_4 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 4 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 4 16) 2 0x13080000=true)

private theorem case_5 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 5 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 5 16) 2 0x13080000=true)

private theorem case_6 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 6 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 6 16) 2 0x13080000=true)

private theorem case_7 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 7 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 7 16) 2 0x13080000=true)

private theorem case_8 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 8 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 8 16) 2 0x130a0000=true)

private theorem case_9 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 9 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 9 16) 2 0x13120000=true)

private theorem case_10 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 10 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 10 16) 2 0x13120000=true)

private theorem case_11 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 11 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 11 16) 7 0x12304a158685004928240013120000=true)

private theorem case_12 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 12 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 12 16) 10 0x26861147b1424ce0206869049f0245c13120000=true)

private theorem case_13 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 13 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 13 16) 5 0x210f30241c04013120000=true)

private theorem case_14 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 14 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 14 16) 0 0x0=true)

private theorem case_15 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 15 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 15 16) 0 0x0=true)

private theorem case_16 : ¬possible 25 418 (guardLists 23 18 417) (family 25 16 18 16 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 418 (guardLists 23 18 417) (family 25 16 18 16 16) 0 0x0=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 417)
    (hit : Erdos142MissingSites.hits 25 417 H) (size : H.card=17) : H⊆column 23 18 := by
  apply forced_last (R:=16) (w:=18) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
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

theorem mixed : w₂ 25 18=418 :=
  close_one_surplus (p:=23) (c:=18) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra23Cores18
end Erdos142NearDiagonal
