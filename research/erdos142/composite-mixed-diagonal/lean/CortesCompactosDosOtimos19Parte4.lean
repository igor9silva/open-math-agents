import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos19Parte4
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_6_16 : ¬possible 21 382 (known 19) (family 21 18 4 6 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 6 16) 26 0xa138588a2c2910174a0161941246126004228040452c4594094e00858073403161a010e2483704aa8450412d4107b083c021d41282088f=true) ⟨xs,choices,ad⟩

private theorem case_6_17 : ¬possible 21 382 (known 19) (family 21 18 4 6 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 6 17) 12 0x14879a1e89098481b201d8a18c50ec288b083c021d412a80891=true) ⟨xs,choices,ad⟩

private theorem case_6_18 : ¬possible 21 382 (known 19) (family 21 18 4 6 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 6 18) 3 0x8224d0d0288b=true) ⟨xs,choices,ad⟩

private theorem case_7_7 : ¬possible 21 382 (known 19) (family 21 18 4 7 7) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 7 7) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_7_8 : ¬possible 21 382 (known 19) (family 21 18 4 7 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 7 8) 4 0x1055822f4a16a096a=true) ⟨xs,choices,ad⟩

private theorem case_7_9 : ¬possible 21 382 (known 19) (family 21 18 4 7 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 7 9) 33 0x388b3046800213004481b10559a1e53004507248051822081120896045512300319c388b1c4814260813818b91c5504338214e389e1c550e2f8114008b524650222011a0096a=true)

private theorem case_7_10 : ¬possible 21 382 (known 19) (family 21 18 4 7 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 7 10) 115 0x1a1e8003a80374c009218d30028037282b12224b14438ab206b24028a16c38c5282b0e1e9201440452830a4031201628b20c6712328915e38c41c6d8e368218a10c62801a4024b12608e4480586241201408c9200e8e1092012900a0466942bd2016900c4805062e4317418bb044f82338219e10ce046624028713c08cd106e942b12016405048060c150606e381708432403460641863084d86250806498014806a007811c818d3341124030110a900c48069a008a03e088548061627c211a18890c5b9e108710c900c4805881a12014900d10390233c211e18900c5b862e411a210880867862ec1148089a04620222011c6096a=true)

private theorem case_7_11 : ¬possible 21 382 (known 19) (family 21 18 4 7 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 7 11) 46 0x12014089e4805a4030519638da0c442402d201830ca1c6c823e081bc08f7086d1037421b6900a48058237c21c010df1044843852018900b48050a26c60f208e048068c09840c020884806082281148089d08440422411b0089804720222011ec096a=true) ⟨xs,choices,ad⟩

private theorem case_7_12 : ¬possible 21 382 (known 19) (family 21 18 4 7 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 7 12) 31 0x12028110c089d4805a403011e4189b10452402d20185044480624035201c206228061603d201a303e1044081904114108a0844823b81148089a047b824241110096a=true) ⟨xs,choices,ad⟩

private theorem case_7_13 : ¬possible 21 382 (known 19) (family 21 18 4 7 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 7 13) 58 0x120650a04805a4028113e900c48062402c917818e20c4d063cc605c3823044382275201819072c01862143130900c10820641831c618f40c82824842210110704829a02490843823141c920bc120e1108088384224422e091d4c01102287138900d048f02214210e900e3401022901214089c0844024701110096a=true) ⟨xs,choices,ad⟩

private theorem case_7_14 : ¬possible 21 382 (known 19) (family 21 18 4 7 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 7 14) 85 0x482b20109414c9066482b3002941c4222e6801284f8c09890b6900c24371a078a140091c0451122f081b248c6148d0a464918438c11c5710048903a900d20658e3252016290f048d84464612e2097181e8817c4112091c1079824d081b028ed2c3210274f02c900d38010221c22362866301924034c09219331c6d883dc715c682a4808022841228211a0c4426009006648702030180c8b03408a0048e06234320a212d049b824bc123a108a0844822781110096a=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(6,16),(6,17),(6,18),(7,7),(7,8),(7,9),(7,10),(7,11),(7,12),(7,13),(7,14)]
theorem checked : ∀ v∈pairs,¬possible 21 382 (known 19) (family 21 18 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_6_16
  · exact case_6_17
  · exact case_6_18
  · exact case_7_7
  · exact case_7_8
  · exact case_7_9
  · exact case_7_10
  · exact case_7_11
  · exact case_7_12
  · exact case_7_13
  · exact case_7_14

#print axioms checked
end CortesCompactosDosOtimos19Parte4
