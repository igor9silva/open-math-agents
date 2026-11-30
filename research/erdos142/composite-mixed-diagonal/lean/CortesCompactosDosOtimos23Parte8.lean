import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace CortesCompactosDosOtimos23Parte8
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_9_14 : ¬possible 25 554 (known 23) (family 25 22 4 9 14) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 14) 86 0x71bcb00f14868a43851b4095358070a3a9601a2926149e920c8319eb00f1c8c8256011d410d20c8c84558327808e4146e8a3f56018512f04b82c03c21a018d0105694134227ab0105807023b431ae193c146a023a011a20956143d0455851b4b00e146b980ec61b2b00f58068827cd006307b3018023a021a428fa047d0255822a0095258068a3dd601e687358071c02cb048483f2c32025416018b011085d04364a01e10eb08760a36412b611571487825bc142408d2=true) ⟨xs,choices,ad⟩

private theorem case_9_15 : ¬possible 25 554 (known 23) (family 25 22 4 9 15) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 15) 46 0x12d6b00f1c78ac048b03eb0112c041c0709178b00f5808981441194403158080a2dc11a0b00e1c3dac03c70d6701b2806045b822da18bd2888a809d602418dd0c631a09960204093242094004315228ac0c5c8436412e008ea086902618142408d2=true) ⟨xs,choices,ad⟩

private theorem case_9_16 : ¬possible 25 554 (known 23) (family 25 22 4 9 16) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 16) 27 0x23b56020b00f5808201a9601cb00f0c69ac041601e700b143b8a2c0b0f03895145f14254515808d140058261c133a08ec08690434c142408d2=true) ⟨xs,choices,ad⟩

private theorem case_9_17 : ¬possible 25 554 (known 23) (family 25 22 4 9 17) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 17) 59 0x2c04c2178682b2c130c1d01196b0121892826d1001630bb206a023e56020980858088e5345316295c14cf8a678536009af18c32c03d6020219604daac044e0a220a758091c15011de09b108e0846785292416830668a32821ecb00f14c18e4943176901314af0a6885342299e14d7826b8133c10d2086a823b8142408d2=true) ⟨xs,choices,ad⟩

private theorem case_9_18 : ¬possible 25 554 (known 23) (family 25 22 4 9 18) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 18) 37 0x784b44489a360533c11b358090c528908058d6301618025102008f10468826c8d1b278bc10d02a0a5602458d71465200a4a154392f24258c239007620a7382a0271c21a410d704da8284811e008d2=true) ⟨xs,choices,ad⟩

private theorem case_9_19 : ¬possible 25 554 (known 23) (family 25 22 4 9 19) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 19) 33 0x61054448866d0d1b0394c40149835cc16070803c349825c41aa19cc5414944bc336a68d9306c161d90052394d1c479212c611c803b382a02780142410d2086c8273011e408d2=true) ⟨xs,choices,ad⟩

private theorem case_9_20 : ¬possible 25 554 (known 23) (family 25 22 4 9 20) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 20) 30 0x23f039735c01183b8c16038a538401e1a4438c70da10e306730d1e03964346c9c2390052388f3814220d4e0a809f908f0903ac142410d2086c8234811e809e3=true) ⟨xs,choices,ad⟩

private theorem case_9_21 : ¬possible 25 554 (known 23) (family 25 22 4 9 21) := by
  rintro ⟨xs,choices,ad,other⟩
  exact verify_sound (by decide +kernel : verify 25 554 (family 25 22 4 9 21) 14 0x339629af08fc827e170029839183e1622ce03688743c078234813f408f6=true) ⟨xs,choices,ad⟩

def pairs : List (ℕ×ℕ) := [(9,14),(9,15),(9,16),(9,17),(9,18),(9,19),(9,20),(9,21)]
theorem checked : ∀ v∈pairs,¬possible 25 554 (known 23) (family 25 22 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_9_14
  · exact case_9_15
  · exact case_9_16
  · exact case_9_17
  · exact case_9_18
  · exact case_9_19
  · exact case_9_20
  · exact case_9_21

#print axioms checked
end CortesCompactosDosOtimos23Parte8
