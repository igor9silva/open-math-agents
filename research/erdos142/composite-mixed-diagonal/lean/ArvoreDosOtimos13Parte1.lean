import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace ArvoreDosOtimos13Parte1
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_0_11 : ¬possible 15 184 (known 13) (family 15 12 4 0 11) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 0 11) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_1_1 : ¬possible 15 184 (known 13) (family 15 12 4 1 1) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 1 1) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_1_2 : ¬possible 15 184 (known 13) (family 15 12 4 1 2) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 1 2) 0 0x0=true) ⟨xs,choices,ad⟩

private theorem case_1_3 : ¬possible 15 184 (known 13) (family 15 12 4 1 3) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 1 3) 1 0x8aa=true) ⟨xs,choices,ad⟩

private theorem case_1_4 : ¬possible 15 184 (known 13) (family 15 12 4 1 4) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 1 4) 1 0x8aa=true) ⟨xs,choices,ad⟩

private theorem case_1_5 : ¬possible 15 184 (known 13) (family 15 12 4 1 5) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 1 5) 59 0xe0c0308c10320c13060a8500a2004140d020fc706018460455140a8503a182a140f022a8902c08aa1c19080b0206e281c081c9a00850022026100802074402608aa0455040e0307248221811822a81154502a042296074115408aa08230810c1154183310120211cb028101610148215c4022081a040b080ac10280855=true) ⟨xs,choices,ad⟩

private theorem case_1_6 : ¬possible 15 184 (known 13) (family 15 12 4 1 6) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 1 6) 56 0x4550c10c6086680210030e0c0a0183043040580008202a680214020c10c4004101514011a008701a402124120414410c810442c0e8205c115440043401080184026402f181186154406a382404270a0403032282b0c2386150603a08aa04550e10010a0185408338c17c4020181a040f04150102c0863=true)

private theorem case_1_7 : ¬possible 15 184 (known 13) (family 15 12 4 1 7) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 1 7) 46 0x70ac0863102b020701036085f2415041507060403204058e0040022201014028c00cd002482614090a118605c305214168a0b4a04a500c34010601ca04a184618170a018d0046801080b8605050ce30470c308c18860a83834040c0419410e808aa=true)

private theorem case_1_8 : ¬possible 15 184 (known 13) (family 15 12 4 1 8) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 1 8) 34 0x702230132813881c430c438420c38861c030c6305b04371a008d002305b08061a00440123005182d821b8d0046801180292030709c206f18219209c10362057083902204103408aa=true) ⟨xs,choices,ad⟩

private theorem case_1_9 : ¬possible 15 184 (known 13) (family 15 12 4 1 9) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 15 184 (family 15 12 4 1 9) 22 0x904840481c270224060bc2864182f0a19070064010180a081c02124087c0c47021f0709c2872083e822301154081c=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(0,11),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9)]
theorem checked : ∀ v∈pairs,¬possible 15 184 (known 13) (family 15 12 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_0_11
  · exact case_1_1
  · exact case_1_2
  · exact case_1_3
  · exact case_1_4
  · exact case_1_5
  · exact case_1_6
  · exact case_1_7
  · exact case_1_8
  · exact case_1_9

#print axioms checked
end ArvoreDosOtimos13Parte1
