import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra23Cores22
private theorem case_0 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 0 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 0 20) 0 0x0=true)

private theorem case_1 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 1 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 1 20) 0 0x0=true)

private theorem case_2 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 2 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 2 20) 0 0x0=true)

private theorem case_3 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 3 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 3 20) 0 0x0=true)

private theorem case_4 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 4 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 4 20) 0 0x0=true)

private theorem case_5 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 5 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 5 20) 0 0x0=true)

private theorem case_6 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 6 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 6 20) 3 0x8274115e70a3=true)

private theorem case_7 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 7 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 7 20) 2 0x13c80000=true)

private theorem case_8 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 8 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 8 20) 2 0x13c80000=true)

private theorem case_9 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 9 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 9 20) 2 0x13c80000=true)

private theorem case_10 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 10 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 10 20) 2 0x13ca0000=true)

private theorem case_11 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 11 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 11 20) 5 0x58eb3c401a31413ca0000=true)

private theorem case_12 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 12 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 12 20) 9 0x12c6594414f10030ee442b02794122e0000=true)

private theorem case_13 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 13 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 13 20) 3 0xa3b4e020092e=true)

private theorem case_14 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 14 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 14 20) 0 0x0=true)

private theorem case_15 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 15 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 15 20) 0 0x0=true)

private theorem case_16 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 16 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 16 20) 0 0x0=true)

private theorem case_17 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 17 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 17 20) 0 0x0=true)

private theorem case_18 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 18 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 18 20) 0 0x0=true)

private theorem case_19 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 19 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 19 20) 0 0x0=true)

private theorem case_20 : ¬possible 25 510 (guardLists 23 22 509) (family 25 20 10 20 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 510 (guardLists 23 22 509) (family 25 20 10 20 20) 0 0x0=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 509)
    (hit : Erdos142MissingSites.hits 25 509 H) (size : H.card=21) : H⊆column 23 22 := by
  apply forced_last (R:=20) (w:=10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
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
  · exact case_19
  · exact case_20

theorem mixed : w₂ 25 22=510 :=
  close_one_surplus (p:=23) (c:=22) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra23Cores22
end Erdos142NearDiagonal
