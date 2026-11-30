import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra23Cores20
private theorem case_0 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 0 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 0 18) 0 0x0=true)

private theorem case_1 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 1 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 1 18) 0 0x0=true)

private theorem case_2 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 2 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 2 18) 0 0x0=true)

private theorem case_3 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 3 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 3 18) 0 0x0=true)

private theorem case_4 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 4 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 4 18) 2 0x330409ab=true)

private theorem case_5 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 5 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 5 18) 2 0x135e0000=true)

private theorem case_6 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 6 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 6 18) 2 0x135e0000=true)

private theorem case_7 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 7 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 7 18) 2 0x136c0000=true)

private theorem case_8 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 8 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 8 18) 2 0x136c0000=true)

private theorem case_9 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 9 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 9 18) 2 0x136c0000=true)

private theorem case_10 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 10 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 10 18) 2 0x136e0000=true)

private theorem case_11 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 11 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 11 18) 5 0x9272477162d0136e0000=true)

private theorem case_12 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 12 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 12 18) 9 0x1440e8a4e8b0cc40f03c261e150136e0000=true)

private theorem case_13 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 13 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 13 18) 5 0x507204971c040136e0000=true)

private theorem case_14 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 14 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 14 18) 0 0x0=true)

private theorem case_15 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 15 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 15 18) 0 0x0=true)

private theorem case_16 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 16 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 16 18) 0 0x0=true)

private theorem case_17 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 17 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 17 18) 0 0x0=true)

private theorem case_18 : ¬possible 25 464 (guardLists 23 20 463) (family 25 18 14 18 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 464 (guardLists 23 20 463) (family 25 18 14 18 18) 0 0x0=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 463)
    (hit : Erdos142MissingSites.hits 25 463 H) (size : H.card=19) : H⊆column 23 20 := by
  apply forced_last (R:=18) (w:=14) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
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
  · exact case_18

theorem mixed : w₂ 25 20=464 :=
  close_one_surplus (p:=23) (c:=20) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra23Cores20
end Erdos142NearDiagonal
