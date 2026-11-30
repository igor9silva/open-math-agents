import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra13Cores12
private theorem case_0 : ¬possible 15 160 (guardLists 13 12 159) (family 15 10 10 0 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 160 (guardLists 13 12 159) (family 15 10 10 0 10) 0 0x0=true)

private theorem case_1 : ¬possible 15 160 (guardLists 13 12 159) (family 15 10 10 1 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 160 (guardLists 13 12 159) (family 15 10 10 1 10) 2 0x30e20889=true)

private theorem case_2 : ¬possible 15 160 (guardLists 13 12 159) (family 15 10 10 2 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 160 (guardLists 13 12 159) (family 15 10 10 2 10) 2 0x11180000=true)

private theorem case_3 : ¬possible 15 160 (guardLists 13 12 159) (family 15 10 10 3 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 160 (guardLists 13 12 159) (family 15 10 10 3 10) 2 0x11200000=true)

private theorem case_4 : ¬possible 15 160 (guardLists 13 12 159) (family 15 10 10 4 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 160 (guardLists 13 12 159) (family 15 10 10 4 10) 2 0x11200000=true)

private theorem case_5 : ¬possible 15 160 (guardLists 13 12 159) (family 15 10 10 5 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 160 (guardLists 13 12 159) (family 15 10 10 5 10) 2 0x11220000=true)

private theorem case_6 : ¬possible 15 160 (guardLists 13 12 159) (family 15 10 10 6 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 160 (guardLists 13 12 159) (family 15 10 10 6 10) 6 0x80262847102b021a011220000=true)

private theorem case_7 : ¬possible 15 160 (guardLists 13 12 159) (family 15 10 10 7 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 160 (guardLists 13 12 159) (family 15 10 10 7 10) 11 0x4805c383d0c2f0e0a89042282c04398217811220000=true)

private theorem case_8 : ¬possible 15 160 (guardLists 13 12 159) (family 15 10 10 8 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 160 (guardLists 13 12 159) (family 15 10 10 8 10) 4 0x141d9200810d60000=true)

private theorem case_9 : ¬possible 15 160 (guardLists 13 12 159) (family 15 10 10 9 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 160 (guardLists 13 12 159) (family 15 10 10 9 10) 0 0x0=true)

private theorem case_10 : ¬possible 15 160 (guardLists 13 12 159) (family 15 10 10 10 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 160 (guardLists 13 12 159) (family 15 10 10 10 10) 0 0x0=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 159)
    (hit : Erdos142MissingSites.hits 15 159 H) (size : H.card=11) : H⊆column 13 12 := by
  apply forced_last (R:=10) (w:=10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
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

theorem mixed : w₂ 15 12=160 :=
  close_one_surplus (p:=13) (c:=12) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra13Cores12
end Erdos142NearDiagonal
