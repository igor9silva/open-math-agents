import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos19Parte6
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_8_14 : ¬possible 21 382 (known 19) (family 21 18 4 8 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 8 14) 58 0x1232900e24380a270906e382a200b82268415650a03c100a1d440ca7046045c02465201c28af1c389014d201e9010480822040b0603076200b822683112600c045c024d0325c093b480702464515e38712029a403d202090104408160c060ec4017044d06224c01808b8049b824bc123e08b1084d842701136096a=true) ⟨xs,choices,ad⟩

private theorem case_8_15 : ¬possible 21 382 (known 19) (family 21 18 4 8 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 8 15) 32 0x480808455300298020c9d8251d300450a114870c3d01260504d0c44941b4b00608b9282b1a0248112485b143b1a0bca0d610b7144e025001264109b084e025a81166089b=true) ⟨xs,choices,ad⟩

private theorem case_8_16 : ¬possible 21 382 (known 19) (family 21 18 4 8 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 8 16) 33 0x507e24420a199300248c54c012600881b009594c00864dc228658a11c328a2c871ac211514870250c1170403b0c4d94134a03a7032341e8255412d4109b04a284280116a089b=true) ⟨xs,choices,ad⟩

private theorem case_8_17 : ¬possible 21 382 (known 19) (family 21 18 4 8 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 8 17) 19 0xa43812aa98024c00921303112506d38070626ca09e703214330a27012d4109b08500226c116e0958=true) ⟨xs,choices,ad⟩

private theorem case_8_18 : ¬possible 21 382 (known 19) (family 21 18 4 8 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 21 382 (family 21 18 4 8 18) 9 0x98024c008828c50c630502c019a024113608b9=true) ⟨xs,choices,ad⟩

private theorem case_9_9 : ¬possible 21 382 (known 19) (family 21 18 4 9 9) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 9 9) 17 0x686e000526008e0a8109b380f9816d3004602014510c2bc516a10bb0457023412018096a=true)

private theorem case_9_10 : ¬possible 21 382 (known 19) (family 21 18 4 9 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 9 10) 50 0xe0a8388b10650a320618e48ca18331a080119e08e5000580031300470544c0116240513c6020202e8a1a890360020000fa60047148605b302622024213608aa0c4a24035300238a4282692230b09e88242c27a202c215010cf240d86224317218b248060238c12d408ae=true)

private theorem case_9_11 : ¬possible 21 382 (known 19) (family 21 18 4 9 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 9 11) 51 0x181b8e0287023046e0822cb098680230071600860ac2097084e06335201838671c2a062c880ba98024c01000349098780c24422202880846001182c8e0fc313e189b280e90150c01840540c572202d1016900d48072403011a4482f1c2014028213608ad103c023d812d408ae=true)

private theorem case_9_12 : ¬possible 21 382 (known 19) (family 21 18 4 9 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 9 12) 73 0x500a1055a4034e004900e1054a403c419a20cb087724031201a900c48072403c118808ee047a843d47164488e2827a4031201e606b2857a403d201a68224807042dc21c211080c781212c41e070474808a403c51e010ef087900038a15e38a44c012600890f86020381a88274b018189d4807a0035101a109b480714078908460072c068626c316410ae0857823bc60a2383e04658242412d408ae=true)

private theorem case_9_13 : ¬possible 21 382 (known 19) (family 21 18 4 9 13) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 21 382 (known 19) (family 21 18 4 9 13) 34 0x620c900c048f2403d201a09060c782203cb03c501d3401a4040001e38da4c0126008f04680013010160a8b018901034008a194c03e30511c1f0232c121c08c208570247012d408ae=true)

def pairs : List (ℕ×ℕ) := [(8,14),(8,15),(8,16),(8,17),(8,18),(9,9),(9,10),(9,11),(9,12),(9,13)]
theorem checked : ∀ v∈pairs,¬possible 21 382 (known 19) (family 21 18 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_8_14
  · exact case_8_15
  · exact case_8_16
  · exact case_8_17
  · exact case_8_18
  · exact case_9_9
  · exact case_9_10
  · exact case_9_11
  · exact case_9_12
  · exact case_9_13

#print axioms checked
end CortesCompactosDosOtimos19Parte6
