import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra23Cores16
private theorem case_0 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 0 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 0 14) 2 0x61b2701b=true)

private theorem case_1 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 1 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 1 14) 2 0x129e0000=true)

private theorem case_2 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 2 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 2 14) 2 0x129e0000=true)

private theorem case_3 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 3 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 3 14) 2 0x129e0000=true)

private theorem case_4 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 4 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 4 14) 2 0x129e0000=true)

private theorem case_5 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 5 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 5 14) 2 0x12b00000=true)

private theorem case_6 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 6 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 6 14) 2 0x12b00000=true)

private theorem case_7 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 7 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 7 14) 2 0x12b00000=true)

private theorem case_8 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 8 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 8 14) 2 0x12b00000=true)

private theorem case_9 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 9 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 9 14) 3 0xa3ec12b60000=true)

private theorem case_10 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 10 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 10 14) 8 0x2c2c96194814e08ec14788244012b60000=true)

private theorem case_11 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 11 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 11 14) 8 0x186a863a451b048940480024a412b60000=true)

private theorem case_12 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 12 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 12 14) 9 0x1146c102ac90fc489304a10245c12b60000=true)

private theorem case_13 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 13 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 13 14) 4 0x243f024bce0040000=true)

private theorem case_14 : ¬possible 25 372 (guardLists 23 16 371) (family 25 14 22 14 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 372 (guardLists 23 16 371) (family 25 14 22 14 14) 0 0x0=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 371)
    (hit : Erdos142MissingSites.hits 25 371 H) (size : H.card=15) : H⊆column 23 16 := by
  apply forced_last (R:=14) (w:=22) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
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

theorem mixed : w₂ 25 16=372 :=
  close_one_surplus (p:=23) (c:=16) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra23Cores16
end Erdos142NearDiagonal
