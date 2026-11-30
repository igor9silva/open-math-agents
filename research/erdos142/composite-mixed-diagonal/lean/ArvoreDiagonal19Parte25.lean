import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal19Parte25
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_10_13 : ¬survives 21 383 (family 21 18 5 10 13) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 10 13) 49 0x20b12c482600cd08431060c898844c51165044242e960ac218820b1185da600c3204092004848430cc0e020f0441004488118840714c0082310b01818b0047202360a0b0900e18389603011885044280f84310a08a580c085b8431021be20b10884824781234096b=true)

private theorem case_10_14 : ¬survives 21 383 (family 21 18 5 10 14) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 10 14) 30 0xc022580c2c1b1c18d300630eb049982470b01898010861a4048117e70052025882c421884871046c0c1c4b0185057280f8431011885058282c823581260096b=true)

private theorem case_10_15 : ¬survives 21 383 (family 21 18 5 10 15) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 10 15) 43 0x2308d01c583614618c1c4b01850470862141641188487010588c1c870f65059300926004218690122c48a600c71da291b147a8e3bc118438bb04a80a3f8317420ab0c63902d4d0845059282c121c09108093f0862121c411b0096b=true)

private theorem case_10_16 : ¬survives 21 383 (family 21 18 5 10 16) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 10 16) 31 0x42e4c024980110978c2ed300630bb4c018c3fc71da38a00c910a3f8118848701c5b0238c70de6012085a92238218808dd1c50102a8118808e3086194160d08408d8=true)

private theorem case_10_17 : ¬survives 21 383 (family 21 18 5 10 17) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 10 17) 23 0x102a8519050592c062600471da30bb4c018230861769803205a082c4714008e0282c862dc5116501f283a825ac218808dd=true)

private theorem case_10_18 : ¬survives 21 383 (family 21 18 5 10 18) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 10 18) 14 0x90e098032c062600490e0685b480702310519040b1283a94114218808dd=true)

private theorem case_11_11 : ¬survives 21 383 (family 21 18 5 11 11) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 11 11) 4 0x862160809088288c=true)

private theorem case_11_12 : ¬survives 21 383 (family 21 18 5 11 12) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 11 12) 3 0x43109088288c=true)

private theorem case_11_13 : ¬survives 21 383 (family 21 18 5 11 13) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 11 13) 3 0x43109088288c=true)

def pairs : List (ℕ×ℕ) := [(10,13),(10,14),(10,15),(10,16),(10,17),(10,18),(11,11),(11,12),(11,13)]
theorem checked : ∀ v∈pairs,¬survives 21 383 (family 21 18 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_10_13
  · exact case_10_14
  · exact case_10_15
  · exact case_10_16
  · exact case_10_17
  · exact case_10_18
  · exact case_11_11
  · exact case_11_12
  · exact case_11_13

#print axioms checked
end ArvoreDiagonal19Parte25
