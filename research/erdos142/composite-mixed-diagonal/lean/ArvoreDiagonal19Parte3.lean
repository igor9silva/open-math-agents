import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal19Parte3
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_3_11 : ¬survives 21 383 (family 21 18 5 3 11) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 3 11) 65 0x505928410e220817250952841122e53006687a242d921c4a0be082c180f920644020705b10620a0d930069802244c02360a16a08d8185a1a178900c300c2403040d0403a181718068c0309032501f283908298c0e030ac302e98158d02c980330418a350517c409624201803c90e2505f240312064a0e420a61c02040dc11f010df047a0212011e6096b=true)

private theorem case_3_12 : ¬survives 21 383 (family 21 18 5 3 12) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 3 12) 54 0x11d8381d081a020e1201238304c018213031c2705d304184378c10050ac10048c024d03220393415020d9300640cb2c4c142d49108090e0c7a0443c61de10f808110413021da800e440696070b03c401d4405a600ca01a705d3041843789032401d086f0e00820983804081b821201212096b=true)

private theorem case_3_13 : ¬survives 21 383 (family 21 18 5 3 13) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 3 13) 30 0x712420c8108986484a15820fa14649229cd0ea382b041d2600ca15838bb1c54043c441a06011101ca600c31dc60600c790c12031e6085104240441c1234096b=true)

private theorem case_3_14 : ¬survives 21 383 (family 21 18 5 3 14) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 3 14) 32 0x48a8c360b080091a341d8c0f8c01428252405840dcd002482810049205450481122049b8445cd05c50192c2002454c0e470671c5e02454a14628242856024c012d60852=true)

private theorem case_3_15 : ¬survives 21 383 (family 21 18 5 3 15) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 3 15) 3 0x102a891306056=true)

private theorem case_4_6 : ¬survives 21 383 (family 21 18 5 4 6) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 4 6) 1 0x969=true)

private theorem case_4_7 : ¬survives 21 383 (family 21 18 5 4 7) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 4 7) 1 0x969=true)

private theorem case_4_8 : ¬survives 21 383 (family 21 18 5 4 8) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 4 8) 1 0x96b=true)

def pairs : List (ℕ×ℕ) := [(3,11),(3,12),(3,13),(3,14),(3,15),(4,6),(4,7),(4,8)]
theorem checked : ∀ v∈pairs,¬survives 21 383 (family 21 18 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_3_11
  · exact case_3_12
  · exact case_3_13
  · exact case_3_14
  · exact case_3_15
  · exact case_4_6
  · exact case_4_7
  · exact case_4_8

#print axioms checked
end ArvoreDiagonal19Parte3
