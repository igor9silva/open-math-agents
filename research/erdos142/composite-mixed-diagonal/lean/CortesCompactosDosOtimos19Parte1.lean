import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos19Parte1
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_3_6 : ¬possible 21 382 (known 19) (family 21 18 4 3 6) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 3 6) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_3_7 : ¬possible 21 382 (known 19) (family 21 18 4 3 7) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 3 7) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_3_8 : ¬possible 21 382 (known 19) (family 21 18 4 3 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 3 8) 4 0x1055822f4a16a096a=true) ⟨xs,choices,ad⟩

private theorem case_3_9 : ¬possible 21 382 (known 19) (family 21 18 4 3 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 3 9) 18 0x80249016000226009105230ba401e921c0707e50721c5510250219820cb045b042ec11a0096a=true)

private theorem case_3_10 : ¬possible 21 382 (known 19) (family 21 18 4 3 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 3 10) 35 0xc2e8911850711811a40140032980144150e100717c685b201f062dc911858901c00840e04058700448028c10c807e28b20c620a23860f648702839020f0109410c908650232411c6096a=true)

private theorem case_3_11 : ¬possible 21 382 (known 19) (family 21 18 4 3 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 3 11) 28 0x145194154a00610392801820e130023026100f1a0412010501604271228431d648700c67142b0e0b668712839020f021c0084c086f8237011ec096a=true) ⟨xs,choices,ad⟩

private theorem case_3_12 : ¬possible 21 382 (known 19) (family 21 18 4 3 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 3 12) 33 0x98013409922843082582a401e9612cb05218dd0c189613020889009304724028e0bc1841480494280708a605d1c5d0e2fcc0be60840418820f021de10f204270242411de096a=true) ⟨xs,choices,ad⟩

private theorem case_3_13 : ¬possible 21 382 (known 19) (family 21 18 4 3 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 3 13) 38 0xa0cc30a41c6594280a0e0300e38118c0dc2050083138239600cc00208352c2a960fc31e219030c82121c090149802401f121c0d09c680118119800c506e18f2106e9011031e0085104240440c12340969=true) ⟨xs,choices,ad⟩

private theorem case_3_14 : ¬possible 21 382 (known 19) (family 21 18 4 3 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 3 14) 14 0xd00e2837181f141c441ba6003341108054d0042824088c024ac12d20852=true) ⟨xs,choices,ad⟩

private theorem case_3_15 : ¬possible 21 382 (known 19) (family 21 18 4 3 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 3 15) 3 0x613420a4604a=true) ⟨xs,choices,ad⟩

private theorem case_4_6 : ¬possible 21 382 (known 19) (family 21 18 4 4 6) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 4 6) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_4_7 : ¬possible 21 382 (known 19) (family 21 18 4 4 7) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 4 7) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_4_8 : ¬possible 21 382 (known 19) (family 21 18 4 4 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 4 8) 4 0x1055822f4a16a096a=true) ⟨xs,choices,ad⟩

private theorem case_4_9 : ¬possible 21 382 (known 19) (family 21 18 4 4 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 4 9) 24 0x183e12270505488180002a6009007a78512c48121c0d0d820a4243c0e1c470e4085d28390213c10b610ba045c042ec11a0096a=true)

private theorem case_4_10 : ¬possible 21 382 (known 19) (family 21 18 4 4 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 4 10) 47 0x6288a10a08414803a4018413a384d18300a2d49066001a4c009c09081ac606b1c389c0353002380130358e1c4e01a304310161e03ce08c90050461921b471b638da206c1a0452018900804222402810ce08c428390213c10ba10cf04658433011c6096a=true)

private theorem case_4_11 : ¬possible 21 382 (known 19) (family 21 18 4 4 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 4 11) 45 0x10ee28478c0dc40b2507204319204011b8086220028a0d4904608642415880302096104408771423c515e08d43439240252010386814629427c11ae28a424462402410ca20a34803922f89142507204218213c10be10e0086f8237811ec096a=true) ⟨xs,choices,ad⟩

private theorem case_4_12 : ¬possible 21 382 (known 19) (family 21 18 4 4 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 4 12) 50 0x40be8023280226008919450171823941cc41e6508f10060218c209608ee08221a040a044184d480496240b0a048b41079961b031be900948040e2e8b09e38992c4d9230c121420cb1c531221cb0da30a71066883c441e618f404218213c21ea10f20430823c41212096a=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(3,13),(3,14),(3,15),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12)]
theorem checked : ∀ v∈pairs,¬possible 21 382 (known 19) (family 21 18 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_3_6
  · exact case_3_7
  · exact case_3_8
  · exact case_3_9
  · exact case_3_10
  · exact case_3_11
  · exact case_3_12
  · exact case_3_13
  · exact case_3_14
  · exact case_3_15
  · exact case_4_6
  · exact case_4_7
  · exact case_4_8
  · exact case_4_9
  · exact case_4_10
  · exact case_4_11
  · exact case_4_12

#print axioms checked
end CortesCompactosDosOtimos19Parte1
