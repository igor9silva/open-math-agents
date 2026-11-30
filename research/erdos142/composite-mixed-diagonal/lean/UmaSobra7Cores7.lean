import UmaSobraComPontoFinal

namespace Erdos142NearDiagonal
open Erdos142OptimizerSearch Erdos142CompositeFinite Erdos142DomainProof
open Erdos142MixedPlateau
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace UmaSobra7Cores7
private theorem case_0 : ¬possible 9 53 (guardLists 7 7 52) (family 9 5 8 0 5) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 53 (guardLists 7 7 52) (family 9 5 8 0 5) 2 0x10500000=true)

private theorem case_1 : ¬possible 9 53 (guardLists 7 7 52) (family 9 5 8 1 5) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 53 (guardLists 7 7 52) (family 9 5 8 1 5) 2 0x10580000=true)

private theorem case_2 : ¬possible 9 53 (guardLists 7 7 52) (family 9 5 8 2 5) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 53 (guardLists 7 7 52) (family 9 5 8 2 5) 3 0x607010580000=true)

private theorem case_3 : ¬possible 9 53 (guardLists 7 7 52) (family 9 5 8 3 5) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 53 (guardLists 7 7 52) (family 9 5 8 3 5) 6 0x4012280c0c0e0208c10580000=true)

private theorem case_4 : ¬possible 9 53 (guardLists 7 7 52) (family 9 5 8 4 5) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 53 (guardLists 7 7 52) (family 9 5 8 4 5) 8 0x880485018280108120207c10580000=true)

private theorem case_5 : ¬possible 9 53 (guardLists 7 7 52) (family 9 5 8 5 5) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 9 53 (guardLists 7 7 52) (family 9 5 8 5 5) 3 0x20a000003002=true)

theorem unique_support {H : Finset ℕ} (fit : H⊆Finset.Icc 1 52)
    (hit : Erdos142MissingSites.hits 9 52 H) (size : H.card=6) : H⊆column 7 7 := by
  apply forced_last (R:=5) (w:=8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fit hit size
  intro a bound
  interval_cases a
  · exact case_0
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5

theorem mixed : w₂ 9 7=53 :=
  close_one_surplus (p:=7) (c:=7) (by decide) (by decide) (by decide) (by decide) (fun _ => unique_support)

#print axioms unique_support
#print axioms mixed
end UmaSobra7Cores7
end Erdos142NearDiagonal
