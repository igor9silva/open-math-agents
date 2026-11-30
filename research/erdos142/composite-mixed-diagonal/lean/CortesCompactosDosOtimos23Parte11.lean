import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte11
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_11_14 : ¬possible 25 554 (known 23) (family 25 22 4 11 14) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 14) 54 0xd04c6022301dac03d6022409c0c69843a4123ab00e04aa8455c22ac50945406921f051603891340088308f05cb00f301288320220e113f0008182c0b1acb8025c0122100e0a838a5146d043b0220e409408ab161408182782d5807921f080f840933803ac04470f038790491825bc14240900=true)

private theorem case_11_15 : ¬possible 25 554 (known 23) (family 25 22 4 11 15) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 15) 47 0x6438c0d411485807981a8520809185807884002230110708b6045b5601c606a5808ac0481240096b04b80c57d6028096c0008ae0097004981044148a2c0420258672c1c901f0a0cab011147b961a0f002507a2c282c04870f0387904928261814240900=true)

private theorem case_11_16 : ¬possible 25 554 (known 23) (family 25 22 4 11 16) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 16) 63 0xa3e8c0d2800258092c03cc0d4291814928a444123a40ca0ca8ac045601e20c3242b0a3dc5230b00f5809ac0441234118408808a4ec122c0985088004604525409890ccf9e1e8130849373c4c065916026b01118bd22184f07a48dc00092e0097004902a5009084612026800b187a8a3b051ee098f2c2dac04870f0387904928267414240900=true)

private theorem case_11_17 : ¬possible 25 554 (known 23) (family 25 22 4 11 17) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 17) 39 0x2701602a70d5580a0004d7004b802443caa050423080294c1c9c355700419a2580a98315110809a02c278c368125240ca204e1619c80c420bb1c6508404812610ea2c49826b81344091c08820440414240900=true)

private theorem case_11_18 : ¬possible 25 554 (known 23) (family 25 22 4 11 18) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 18) 37 0x14580bae00910f23160482c084610052393a44339e2c1602ab8020cdfac058928c317804db9613c61b40929206510270514820bb1c6508404812610ec2c498271c1372110408808247814240900=true)

private theorem case_11_19 : ¬possible 25 554 (known 23) (family 25 22 4 11 19) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 19) 36 0x5c0100054438ca82d580b88640a210802918b01c1a092000927344c0840472ee591f1cbbac0595058315f248e903ec4316902a401498174614e980104f00c23c13a0110405090441c12400900=true)

private theorem case_11_20 : ¬possible 25 554 (known 23) (family 25 22 4 11 20) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 20) 30 0x438c5920000b02814c214b80244200e29423d2591f1cbb9842570023960207d8c5d90052b01704fc8284813ca60b030181613cf07a38780c769a00812440900=true)

private theorem case_11_21 : ¬possible 25 554 (known 23) (family 25 22 4 11 21) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 25 554 (known 23) (family 25 22 4 11 21) 20 0xb88461005229a45c00903ed1080397710e306439700448562082163a4e10e881304fe1e25c12480900=true)

def pairs : List (ℕ×ℕ) := [(11,14),(11,15),(11,16),(11,17),(11,18),(11,19),(11,20),(11,21)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_11_14
  · exact case_11_15
  · exact case_11_16
  · exact case_11_17
  · exact case_11_18
  · exact case_11_19
  · exact case_11_20
  · exact case_11_21

#print axioms checked
end CortesCompactosDosOtimos23Parte11
