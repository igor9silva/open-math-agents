import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos19Parte3
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_5_15 : ¬possible 21 382 (known 19) (family 21 18 4 5 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 5 15) 28 0x4c0106508d0ca608a0895981906086205f3c011a0c490a238c420559e01cb00e70020c308817c4072780f04a0044b020c808620832825a810f4092c=true) ⟨xs,choices,ad⟩

private theorem case_5_16 : ¬possible 21 382 (known 19) (family 21 18 4 5 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 5 16) 12 0x14151a060a028112b0c8c8e3450020484828220419c10f8087b=true) ⟨xs,choices,ad⟩

private theorem case_5_17 : ¬possible 21 382 (known 19) (family 21 18 4 5 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 5 17) 3 0xa43cc1000952=true) ⟨xs,choices,ad⟩

private theorem case_6_6 : ¬possible 21 382 (known 19) (family 21 18 4 6 6) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 6 6) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_6_7 : ¬possible 21 382 (known 19) (family 21 18 4 6 7) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 6 7) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_6_8 : ¬possible 21 382 (known 19) (family 21 18 4 6 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 6 8) 4 0x1055822f4a16a096a=true) ⟨xs,choices,ad⟩

private theorem case_6_9 : ¬possible 21 382 (known 19) (family 21 18 4 6 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 6 9) 54 0xe50254c011e10930043865244398234d0f228b5184d082dc61904076204e12328a130188c0848842ec717c48ca480486208211a50981c48022e050ba50163823021c92012189b1c45a4024a13050b5185a862e4c054900c10521232830fe08900442022ec217810bb244e021d411a0096a=true)

private theorem case_6_10 : ¬possible 21 382 (known 19) (family 21 18 4 6 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 6 10) 53 0x9008000e14158e0a89801202a10274d0f428b614668e310d04a4012480424025201430af1c6d8e368218c900948050232c219808cb480512028d09a900d2445861e41196900a48049232820f008ce2c4e0e2392012108d083c0432811201075044482310110608cf0867821d411c6096a=true)

private theorem case_6_11 : ¬possible 21 382 (known 19) (family 21 18 4 6 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 6 11) 45 0x208148050a32c71b4900a203d0c328719608f8206f023dc81ba10db4804a4025201408de086f862f011be900a0c28a402c30c408e008708a0a8d07a20cb48052402c604618790c670224011141075083b02360110a08e20871021d411ec096a=true) ⟨xs,choices,ad⟩

private theorem case_6_12 : ¬possible 21 382 (known 19) (family 21 18 4 6 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 6 12) 31 0x832c11129009480516264818a587818538833441e220f30877021b46024900c4805821ac10e8900b48060a0f020f210780446823b8110e08f5087a821d41212096a=true) ⟨xs,choices,ad⟩

private theorem case_6_13 : ¬possible 21 382 (known 19) (family 21 18 4 6 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 6 13) 51 0xe354815650a14804a402810d8900c044694260120a107608839428080241074401b881c92014508f303f901d451b830af2c50843e0320688243028141e8a16a1905244a8a37c21de40d80881a60093002086f48078223c120610780490841d42210091c0484021d41112096a=true) ⟨xs,choices,ad⟩

private theorem case_6_14 : ¬possible 21 382 (known 19) (family 21 18 4 6 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 6 14) 63 0x24035201828500c3b921c0111a204e088d20025003878081026081c91016307d2c192007430ea18620c278618cf02698020437a60052020207c242d9a12040982072202282235300298020c278618c126878134c01021bd30029010181192028f010204c103910114111a98014c010613c30c6093704978446c20ea1076043a8246c1116096a=true) ⟨xs,choices,ad⟩

private theorem case_6_15 : ¬possible 21 382 (known 19) (family 21 18 4 6 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 6 15) 33 0x5852301492038e032094b4c010c390915c98024c010a40491949801108a923002258092c04378c0f8a0765061144502240d05e701b141e0250020f2107804b5021d4125c088d=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(5,15),(5,16),(5,17),(6,6),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(6,13),(6,14),(6,15)]
theorem checked : ∀ v∈pairs,¬possible 21 382 (known 19) (family 21 18 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_5_15
  · exact case_5_16
  · exact case_5_17
  · exact case_6_6
  · exact case_6_7
  · exact case_6_8
  · exact case_6_9
  · exact case_6_10
  · exact case_6_11
  · exact case_6_12
  · exact case_6_13
  · exact case_6_14
  · exact case_6_15

#print axioms checked
end CortesCompactosDosOtimos19Parte3
