import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos19Parte0
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_0_6 : ¬possible 21 382 (known 19) (family 21 18 4 0 6) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 0 6) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_0_7 : ¬possible 21 382 (known 19) (family 21 18 4 0 7) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 0 7) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_0_8 : ¬possible 21 382 (known 19) (family 21 18 4 0 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 0 8) 4 0x1055822f4a16a096a=true) ⟨xs,choices,ad⟩

private theorem case_0_9 : ¬possible 21 382 (known 19) (family 21 18 4 0 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 0 9) 15 0x40000280a4c010426c4018386504090c2e89098287e3436022c011a0096a=true)

private theorem case_0_10 : ¬possible 21 382 (known 19) (family 21 18 4 0 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 0 10) 21 0x15000b0600c9098685b20028600c700248040409a6004a0ac28b524461e128b04408e304b50237c102208c3=true)

private theorem case_0_11 : ¬possible 21 382 (known 19) (family 21 18 4 0 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 0 11) 12 0x20039400cf08428d824471a12811ec10db04b5023c8102608d6=true) ⟨xs,choices,ad⟩

private theorem case_0_12 : ¬possible 21 382 (known 19) (family 21 18 4 0 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 0 12) 3 0x1400cc0160815=true) ⟨xs,choices,ad⟩

private theorem case_1_6 : ¬possible 21 382 (known 19) (family 21 18 4 1 6) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 1 6) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_1_7 : ¬possible 21 382 (known 19) (family 21 18 4 1 7) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 1 7) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_1_8 : ¬possible 21 382 (known 19) (family 21 18 4 1 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 1 8) 4 0x1055822f4a16a096a=true) ⟨xs,choices,ad⟩

private theorem case_1_9 : ¬possible 21 382 (known 19) (family 21 18 4 1 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 1 9) 18 0x4080e24010a028800898020c108426c7032201f1c328c2e89098287e3436022c811a0096a=true)

private theorem case_1_10 : ¬possible 21 382 (known 19) (family 21 18 4 1 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 1 10) 31 0x5c101c40050c01900153002301c24261a16d300438a4401b88008800a9801200c84018a00298012402020984156783714490c1e8b070683304120231411c6096a=true)

private theorem case_1_11 : ¬possible 21 382 (known 19) (family 21 18 4 1 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 1 11) 24 0x4c011400d30028037244702038501a20232801a6004601818eb105c020a0611e38680c670a314d0e25837047b025a8104c08d8=true) ⟨xs,choices,ad⟩

private theorem case_1_12 : ¬possible 21 382 (known 19) (family 21 18 4 1 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 1 12) 9 0x28221c0b9c15051da685f0484825a811d60828=true) ⟨xs,choices,ad⟩

private theorem case_1_13 : ¬possible 21 382 (known 19) (family 21 18 4 1 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 1 13) 3 0xe05c10546020=true) ⟨xs,choices,ad⟩

private theorem case_2_6 : ¬possible 21 382 (known 19) (family 21 18 4 2 6) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 2 6) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_2_7 : ¬possible 21 382 (known 19) (family 21 18 4 2 7) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 2 7) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_2_8 : ¬possible 21 382 (known 19) (family 21 18 4 2 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 2 8) 4 0x1055822f4a16a096a=true) ⟨xs,choices,ad⟩

private theorem case_2_9 : ¬possible 21 382 (known 19) (family 21 18 4 2 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 2 9) 22 0x4036980230018000c401098024003a40541070705424260e0b0605c606b204604328c0ba48ca085d822d011a0096a=true)

private theorem case_2_10 : ¬possible 21 382 (known 19) (family 21 18 4 2 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 2 10) 40 0x1450941c8400a9801100c00060800a980124260e290e01808204c009a0089008500a1c008809c3040081f4c00920104038281e4802820e4519818b9144e1c118a15e08c228388c3702192083708650231c11c6096a=true)

private theorem case_2_11 : ¬possible 21 382 (known 19) (family 21 18 4 2 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 2 11) 33 0x40d628389400c204e10144c00a6005200e5003041408088601828204c009400d3002300c180f92040a02c083b0c7586338a0cc705b3438941c821b410db047b025a811b40839=true) ⟨xs,choices,ad⟩

private theorem case_2_12 : ¬possible 21 382 (known 19) (family 21 18 4 2 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 2 12) 19 0x140153004201c4c0094010107a48a124640a37c819850a00876823b031b4584c0484825a811da083b=true) ⟨xs,choices,ad⟩

private theorem case_2_13 : ¬possible 21 382 (known 19) (family 21 18 4 2 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 2 13) 13 0x28372417883dca14218f4146f0a32c516c1103048e025a81200083d=true) ⟨xs,choices,ad⟩

private theorem case_2_14 : ¬possible 21 382 (known 19) (family 21 18 4 2 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 2 14) 3 0xa0dc905e083f=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(2,14)]
theorem checked : ∀ v∈pairs,¬possible 21 382 (known 19) (family 21 18 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_0_6
  · exact case_0_7
  · exact case_0_8
  · exact case_0_9
  · exact case_0_10
  · exact case_0_11
  · exact case_0_12
  · exact case_1_6
  · exact case_1_7
  · exact case_1_8
  · exact case_1_9
  · exact case_1_10
  · exact case_1_11
  · exact case_1_12
  · exact case_1_13
  · exact case_2_6
  · exact case_2_7
  · exact case_2_8
  · exact case_2_9
  · exact case_2_10
  · exact case_2_11
  · exact case_2_12
  · exact case_2_13
  · exact case_2_14

#print axioms checked
end CortesCompactosDosOtimos19Parte0
