import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte6
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_8_12 : ¬possible 25 554 (known 23) (family 25 22 4 8 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 8 12) 90 0x4448565c00944e87232882c14751035cc1fab00b2c759c274b1d478043c11822dd109e3939189d024809246193d2476084844186505a203e082b431d4b00b5c00a40a8a1d639193808162f16012b00b147a92038f14ab00b2c75904dc826cb00b580602474417a0926106f82354124e11270894022dd6014906e386b2e004f0fc48bf24801c3544276191d048e88489601c212408928449081aeb00e58078823d601a682b5807ac039601620bd105d842fc21780923046e022ec12820a12=true)

private theorem case_8_13 : ¬possible 25 554 (known 23) (family 25 22 4 8 13) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 8 13) 84 0x146d16300718cb00b14750e318419258c014668a374518e28f058068235560161938501a28094420eb00e109c8237012b20941289b84504a27208d2085e0450051c808cc14750a3284276193c58072c02c51be28c104980c2ec11aab00c5805824e851c8093e089d024cc718e18bc14622c031601818bd185e024b85182b00e049e2c02d601810b7182d8e14450f2b00f049e2c02c516008ba085c0a1e8127e11401472023701286113f147b822ec12b00a12=true) ⟨xs,choices,ad⟩

private theorem case_8_14 : ¬possible 25 554 (known 23) (family 25 22 4 8 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 8 14) 36 0x58062c02d601cb00d08ab2c02d601828d9580608310417cb00e109cac031601609525806aa030a09850721048081e4908048010856842a811b8113a08b6082ec11a2095708ab822ec12de0a12=true) ⟨xs,choices,ad⟩

private theorem case_8_15 : ¬possible 25 554 (known 23) (family 25 22 4 8 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 8 15) 33 0x580158078237c12d6b00e0c9a9440d601a18a358079013c11a8096d04c4085a4900220ad5806884e4a018b00f580704364427610a00869045b82176096e046982618142408bb=true) ⟨xs,choices,ad⟩

private theorem case_8_16 : ¬possible 25 554 (known 23) (family 25 22 4 8 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 8 16) 26 0x708cb0115807ac04013061184104596358c15458ab047002609601e08b1045d082f4411a20bb08c282674130a0a12085e842f011aa08bb=true) ⟨xs,choices,ad⟩

private theorem case_8_17 : ¬possible 25 554 (known 23) (family 25 22 4 8 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 8 17) 38 0x727650eb1cb006615602248ea28240e294c0ba58be2c36100dc311c18950c5e86298a1e8904c287a1a2a0c17c584628699c0e46262209f3430862ec314e188d3429826b8217e10bc04ce0235c11760a12=true) ⟨xs,choices,ad⟩

private theorem case_8_18 : ¬possible 25 554 (known 23) (family 25 22 4 8 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 8 18) 37 0x21864c27944e8430cb01118a494120c0ba38a52875a4004311c18950c5e862a43336809d30760666d10ce49002c231c0e4c17c10cb3430862ec314e189034298271c217e10bc0509026cc117608d9=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(8,12),(8,13),(8,14),(8,15),(8,16),(8,17),(8,18)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_8_12
  · exact case_8_13
  · exact case_8_14
  · exact case_8_15
  · exact case_8_16
  · exact case_8_17
  · exact case_8_18

#print axioms checked
end CortesCompactosDosOtimos23Parte6
