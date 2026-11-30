import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal13Parte5
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_4_9 : ¬survives 15 185 (family 15 12 5 4 9) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 4 9) 90 0x10701825300616054207010450c448a1c420fa285b143986230211c087d1c270e1187022203a10118c004106a084534018e0b4b0263055043d820c8108a30271c0f900283062400f2804140088002283e100e8c0145034102514139000c30cc0834084718020110268010c139201060c84046083a061a060461871180f90004106c18340c1b0e0b4606a38221c08880743086102d101a02128603e28192401040c4d002188e04401802c800630131c0b0e02420680892084182230108608ab=true)

private theorem case_4_10 : ¬survives 15 185 (family 15 12 5 4 10) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 4 10) 57 0x400a081b080d4a00c181d0c0d1a0081156500234008228c40ec18752002840b4304a6801280402238d0044021084e8623c311a088d084e022ac211c208134018211c50160835240b8806c7008480420169400c311c188c3004822301144304d0c1518020311c60093401020bc6066182810228c0ec20700845=true)

private theorem case_4_11 : ¬survives 15 185 (family 15 12 5 4 11) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 4 11) 17 0x600a1c18020cc106c600a20161a00460c0109d20050808c600208353401822ac20700847=true)

private theorem case_4_12 : ¬survives 15 185 (family 15 12 5 4 12) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 4 12) 6 0x11543816041a9a00c20740849=true)

private theorem case_5_5 : ¬survives 15 185 (family 15 12 5 5 5) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 5 5) 1 0x8ab=true)

private theorem case_5_6 : ¬survives 15 185 (family 15 12 5 5 6) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 5 6) 42 0x1156285b045594020208808ab200d822a820a6183a240b18018403e182f0455822a8b00a6801101d022a83086402230030c004207018443401822a8d00228303401900b060c810540c219a008503c1045042b0219860ca0863=true)

private theorem case_5_7 : ¬survives 15 185 (family 15 12 5 5 7) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 5 7) 67 0x81bc50e430461c240e140408c3060082f901243092384820248416060a64049042b920ecc0106005281098024b032106634018c19020cc384e18009a004d0063856042d041148090600a34008611040ac580834008c11410c6104518290e15850e6184918228e15820cc205b082c0411470ac60081435081c47090680330040a18020e428700c38821d810e808ab=true)

def pairs : List (ℕ×ℕ) := [(4,9),(4,10),(4,11),(4,12),(5,5),(5,6),(5,7)]
theorem checked : ∀ v∈pairs,¬survives 15 185 (family 15 12 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_4_9
  · exact case_4_10
  · exact case_4_11
  · exact case_4_12
  · exact case_5_5
  · exact case_5_6
  · exact case_5_7

#print axioms checked
end ArvoreDiagonal13Parte5
