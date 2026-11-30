import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra13Cores10
private theorem case_0 : ¬possible 15 134 (guardLists 13 10 133) (family 15 8 14 0 8) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 134 (guardLists 13 10 133) (family 15 8 14 0 8) 2 0x10de0000=true)

private theorem case_1 : ¬possible 15 134 (guardLists 13 10 133) (family 15 8 14 1 8) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 134 (guardLists 13 10 133) (family 15 8 14 1 8) 2 0x10de0000=true)

private theorem case_2 : ¬possible 15 134 (guardLists 13 10 133) (family 15 8 14 2 8) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 134 (guardLists 13 10 133) (family 15 8 14 2 8) 2 0x10ee0000=true)

private theorem case_3 : ¬possible 15 134 (guardLists 13 10 133) (family 15 8 14 3 8) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 134 (guardLists 13 10 133) (family 15 8 14 3 8) 2 0x10ee0000=true)

private theorem case_4 : ¬possible 15 134 (guardLists 13 10 133) (family 15 8 14 4 8) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 134 (guardLists 13 10 133) (family 15 8 14 4 8) 2 0x10ee0000=true)

private theorem case_5 : ¬possible 15 134 (guardLists 13 10 133) (family 15 8 14 5 8) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 134 (guardLists 13 10 133) (family 15 8 14 5 8) 3 0x616c10ee0000=true)

private theorem case_6 : ¬possible 15 134 (guardLists 13 10 133) (family 15 8 14 6 8) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 134 (guardLists 13 10 133) (family 15 8 14 6 8) 7 0xa0e4507408520c29021a010ee0000=true)

private theorem case_7 : ¬possible 15 134 (guardLists 13 10 133) (family 15 8 14 7 8) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 134 (guardLists 13 10 133) (family 15 8 14 7 8) 7 0x4605e400210248217810ee0000=true)

private theorem case_8 : ¬possible 15 134 (guardLists 13 10 133) (family 15 8 14 8 8) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 134 (guardLists 13 10 133) (family 15 8 14 8 8) 3 0xc0bc10d64802=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 133)
    (hit : Erdos142MissingSites.hits 15 133 H) (size : H.card=9) : H⊆column 13 10 := by
  apply forced_last (R:=8) (w:=14) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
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

theorem mixed : w₂ 15 10=134 :=
  close_one_surplus (p:=13) (c:=10) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra13Cores10
end Erdos142NearDiagonal
