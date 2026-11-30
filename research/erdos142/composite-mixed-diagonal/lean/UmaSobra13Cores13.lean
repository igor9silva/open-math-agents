import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra13Cores13
private theorem case_0 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 0 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 0 11) 0 0x0=true)

private theorem case_1 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 1 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 1 11) 0 0x0=true)

private theorem case_2 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 2 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 2 11) 2 0x113a482f=true)

private theorem case_3 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 3 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 3 11) 2 0x113a0000=true)

private theorem case_4 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 4 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 4 11) 2 0x113a0000=true)

private theorem case_5 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 5 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 5 11) 2 0x113c0000=true)

private theorem case_6 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 6 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 6 11) 6 0x602e2847182c021a0113c0000=true)

private theorem case_7 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 7 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 7 11) 9 0x10c248c11450bc384a043a82178113c0000=true)

private theorem case_8 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 8 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 8 11) 4 0x141d9200810d60000=true)

private theorem case_9 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 9 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 9 11) 0 0x0=true)

private theorem case_10 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 10 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 10 11) 0 0x0=true)

private theorem case_11 : ¬possible 15 173 (guardLists 13 13 172) (family 15 11 8 11 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 173 (guardLists 13 13 172) (family 15 11 8 11 11) 0 0x0=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 172)
    (hit : Erdos142MissingSites.hits 15 172 H) (size : H.card=12) : H⊆column 13 13 := by
  apply forced_last (R:=11) (w:=8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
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

theorem mixed : w₂ 15 13=173 :=
  close_one_surplus (p:=13) (c:=13) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra13Cores13
end Erdos142NearDiagonal
