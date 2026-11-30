import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos19Parte2
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_4_13 : ¬possible 21 382 (known 19) (family 21 18 4 4 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 4 13) 44 0x20068e015300250980c78160cc120268030822240252010281048058219ca16a28294411100c851cc60502c4c9031851bc28bc303f960cc907258511c5c883d071b408640828181d01242084304278413c22101107048e0218c1208096a=true) ⟨xs,choices,ad⟩

private theorem case_4_14 : ¬possible 21 382 (known 19) (family 21 18 4 4 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 4 14) 30 0x6174586024198e0343078184d2c249401c30c458602c3b16124309e9802382d200f4709a68091c24064149008084f08288445c125e11180828025a8122e0865=true) ⟨xs,choices,ad⟩

private theorem case_4_15 : ¬possible 21 382 (known 19) (family 21 18 4 4 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 4 15) 16 0x340e120ac109048041c00883d851c019043402120cca04a6803049f825a420a40865=true) ⟨xs,choices,ad⟩

private theorem case_4_16 : ¬possible 21 382 (known 19) (family 21 18 4 4 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 4 16) 3 0x44ac71a2606b=true) ⟨xs,choices,ad⟩

private theorem case_5_6 : ¬possible 21 382 (known 19) (family 21 18 4 5 6) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 5 6) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_5_7 : ¬possible 21 382 (known 19) (family 21 18 4 5 7) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 5 7) 1 0x969=true) ⟨xs,choices,ad⟩

private theorem case_5_8 : ¬possible 21 382 (known 19) (family 21 18 4 5 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 5 8) 4 0x1055822f4a16a096a=true) ⟨xs,choices,ad⟩

private theorem case_5_9 : ¬possible 21 382 (known 19) (family 21 18 4 5 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 5 9) 30 0xb12030b5104994215103800061c1194089300478422044922446174706530469029c611218a414510c2bc10de10670853021b810c408ba085d042ec11a0096a=true)

private theorem case_5_10 : ¬possible 21 382 (known 19) (family 21 18 4 5 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 5 10) 46 0xf0a4001b1c009206d300280311445a4020b13e28cd1c541c118709a3069184794285201030af1c6d8e368612c489c0c67081e010fc589b043b8e36c20c638cb2c5006334317218ba0c31862ec20c408760462021c010c408cd08678433811c6096a=true)

private theorem case_5_11 : ¬possible 21 382 (known 19) (family 21 18 4 5 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 5 11) 45 0x481b40198e1a0818a30452c2712194619438cb2445823e1201040de047b90374b12658900c70862f12014184e0c3a062ec10c2900c4804a402c30c228cc047c082e0319a18ba0c670418820c60877046c0218810e408e008700438411ec096a=true) ⟨xs,choices,ad⟩

private theorem case_5_12 : ¬possible 21 382 (known 19) (family 21 18 4 5 12) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 5 12) 62 0x702e085f480410048609a900828460436cb11418da105b8e3bc20e8580d08248a0dd2018404404308417cc018087608321820c11e408ec381e162103190282924078c038c00c401a1407023c4602630610c310218010ae283c14338a13ca15c9009342f9202120181067102b0a2d45074106230420218810e810f5087a023cc1212096a=true) ⟨xs,choices,ad⟩

private theorem case_5_13 : ¬possible 21 382 (known 19) (family 21 18 4 5 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 5 13) 41 0x80362c1e961dc31c2186208768a2dd005658622c278a0f0c040580c2c038613810c2304524050c039201a1861043b8418c808a684e28338a378420858a20c83063cc31c018f404310418822101107048e0241810ec096a=true) ⟨xs,choices,ad⟩

private theorem case_5_14 : ¬possible 21 382 (known 19) (family 21 18 4 5 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 5 14) 49 0x38d12c4d06414903638014404900dc10b4900d0c838e2f8911c48a1343c021f490b650321032142b81268087a284c26004e0ca481618219601d006e190b0c3a063d4700258530c3b0c2f430c61906206b10278126e092f04310446420c8111a0831821e01232096a=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(4,13),(4,14),(4,15),(4,16),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(5,12),(5,13),(5,14)]
theorem checked : ∀ v∈pairs,¬possible 21 382 (known 19) (family 21 18 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_4_13
  · exact case_4_14
  · exact case_4_15
  · exact case_4_16
  · exact case_5_6
  · exact case_5_7
  · exact case_5_8
  · exact case_5_9
  · exact case_5_10
  · exact case_5_11
  · exact case_5_12
  · exact case_5_13
  · exact case_5_14

#print axioms checked
end CortesCompactosDosOtimos19Parte2
