import PadroesDosOtimosPequenos

open Erdos142DomainProof Erdos142CompositeFinite Erdos142OptimizerSearch
namespace ArvoreDosOtimos13Parte10
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_6_10 : ¬possible 15 184 (known 13) (family 15 12 4 6 10) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 6 10) 64 0x828100904096302f181e920248002302c24049205c9048303f1c11080d410a2184620050222440da304714380622470ac40043003800301140580114330e158d004206d200b1008c115410911c2b1006cd004501534010a1a8a02a306104528a1b4702a30400842061e0702a48161c109000410a0204914259008c705e18440c1c8219420a8085f=true)

private theorem case_6_11 : ¬possible 15 184 (known 13) (family 15 12 4 6 11) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 6 11) 31 0x80f85080580710231008470ac500c18218003460c448241c110a0b420ae580a340104110405a5015340106238a02a6801084d8e0c0405e50070c22822a820a40861=true)

private theorem case_6_12 : ¬possible 15 184 (known 13) (family 15 12 4 6 12) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 6 12) 21 0x8511c0a9a004d0041845180b90004706018461c180e004602e000e20109a008a02a283810299802420a80863=true)

private theorem case_7_7 : ¬possible 15 184 (known 13) (family 15 12 4 7 7) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 7 7) 22 0x8062500c082a140180030482620009a004a0563854042f0a17c7060501534008a0f020a838303005920c810e808aa=true)

private theorem case_7_8 : ¬possible 15 184 (known 13) (family 15 12 4 7 8) := by
  exact verifyPlus_sound (by decide +kernel : verifyPlus 15 184 (known 13) (family 15 12 4 7 8) 74 0x20a8600b1c0a86114800268010441061b460c6207f14338a0b4b016085e142f8e0c030da2871104010004807e600a1c180c080408c105f0c3f9803040fe186d300504150c0100019082a1a004408c58062c0a0417c10dc187f103f0221030fa1054182f1203c8078105f0437061f440fe303a0832920c87060600a30059803020a840013400861ec60744832181d0e110c0160871104002214110208aa=true)

def pairs : List (ℕ×ℕ) := [(6,10),(6,11),(6,12),(7,7),(7,8)]
theorem checked : ∀ v∈pairs,¬possible 15 184 (known 13) (family 15 12 4 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact case_6_10
  · exact case_6_11
  · exact case_6_12
  · exact case_7_7
  · exact case_7_8

#print axioms checked
end ArvoreDosOtimos13Parte10
