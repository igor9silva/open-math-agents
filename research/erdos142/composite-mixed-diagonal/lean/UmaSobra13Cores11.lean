import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra13Cores11
private theorem case_0 : ¬possible 15 147 (guardLists 13 11 146) (family 15 9 12 0 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 147 (guardLists 13 11 146) (family 15 9 12 0 9) 2 0x40b4087a=true)

private theorem case_1 : ¬possible 15 147 (guardLists 13 11 146) (family 15 9 12 1 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 147 (guardLists 13 11 146) (family 15 9 12 1 9) 2 0x11020000=true)

private theorem case_2 : ¬possible 15 147 (guardLists 13 11 146) (family 15 9 12 2 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 147 (guardLists 13 11 146) (family 15 9 12 2 9) 2 0x11020000=true)

private theorem case_3 : ¬possible 15 147 (guardLists 13 11 146) (family 15 9 12 3 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 147 (guardLists 13 11 146) (family 15 9 12 3 9) 2 0x11020000=true)

private theorem case_4 : ¬possible 15 147 (guardLists 13 11 146) (family 15 9 12 4 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 147 (guardLists 13 11 146) (family 15 9 12 4 9) 2 0x11040000=true)

private theorem case_5 : ¬possible 15 147 (guardLists 13 11 146) (family 15 9 12 5 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 147 (guardLists 13 11 146) (family 15 9 12 5 9) 2 0x11080000=true)

private theorem case_6 : ¬possible 15 147 (guardLists 13 11 146) (family 15 9 12 6 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 147 (guardLists 13 11 146) (family 15 9 12 6 9) 8 0xc338e0bc8012402204288219811080000=true)

private theorem case_7 : ¬possible 15 147 (guardLists 13 11 146) (family 15 9 12 7 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 147 (guardLists 13 11 146) (family 15 9 12 7 9) 11 0x47046205420049201420c6303a043a8217811080000=true)

private theorem case_8 : ¬possible 15 147 (guardLists 13 11 146) (family 15 9 12 8 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 147 (guardLists 13 11 146) (family 15 9 12 8 9) 4 0x440821ac90160000=true)

private theorem case_9 : ¬possible 15 147 (guardLists 13 11 146) (family 15 9 12 9 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 147 (guardLists 13 11 146) (family 15 9 12 9 9) 0 0x0=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 146)
    (hit : Erdos142MissingSites.hits 15 146 H) (size : H.card=10) : H⊆column 13 11 := by
  apply forced_last (R:=9) (w:=12) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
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

theorem mixed : w₂ 15 11=147 :=
  close_one_surplus (p:=13) (c:=11) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra13Cores11
end Erdos142NearDiagonal
