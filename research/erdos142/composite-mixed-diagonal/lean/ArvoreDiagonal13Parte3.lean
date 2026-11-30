import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal13Parte3
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_2_9 : ¬survives 15 185 (family 15 12 5 2 9) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 2 9) 80 0x103f8a1cc311c205c28151409c805068020c388c08480061819080d8c0081032303f240e0603040086801083f0223450e63065181f9009ca04818023400861b4b03c200324008a04450103002140a8c05470ac38041832120d410f838470c378818c201838030c0c0e024601e280b100c82044105a2023140586040801e381914040e0102050581814389a004804c400e20008e04480021029080c8a024500e101a084082230105208ab=true)

private theorem case_2_10 : ¬survives 15 185 (family 15 12 5 2 10) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 2 10) 24 0x2804900383004380424008c08c11182873182d0a1cc70ac088c182d1a0086046281928049402460084802180484070700a082b=true)

private theorem case_2_11 : ¬survives 15 185 (family 15 12 5 2 11) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 2 11) 4 0x181192098105a482f=true)

private theorem case_2_12 : ¬survives 15 185 (family 15 12 5 2 12) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 2 12) 0 0x0=true)

private theorem case_3_3 : ¬survives 15 185 (family 15 12 5 3 3) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 3 3) 1 0x8aa=true)

private theorem case_3_4 : ¬survives 15 185 (family 15 12 5 3 4) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 3 4) 1 0x8aa=true)

private theorem case_3_5 : ¬survives 15 185 (family 15 12 5 3 5) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 3 5) 1 0x8ab=true)

private theorem case_3_6 : ¬survives 15 185 (family 15 12 5 3 6) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 3 6) 49 0x8aa0455822ac508e6803042a8c19010ca08aa28031804050566803042a8219840b63065045516018403e30010413180141044101808138a044603e48083400860c8107068031015020e0d006204f141f080285028200a180098014202c282a041b040d020a80863=true)

private theorem case_3_7 : ¬survives 15 185 (family 15 12 5 3 7) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 3 7) 71 0x14008b00e181b34009801850e6302b182906190c00e303a141c8a07c205830040c129802020b0400a340198028a0040826081904078104c083a3400820d06022182a0c2b8c1348070204914398e15830c818571c210a11c20b018561c211602010c248040c1286060b02a083c300398024708428070813880b4b014181f140382098b0146801043a04094605808361823820c810e608ab=true)

private theorem case_3_8 : ¬survives 15 185 (family 15 12 5 3 8) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 3 8) 75 0xc0b09058083c04378c134708c2080182d820cc60b4204d20168a14c50a8384e0c2b8c0ec10e6680114040209010e6680118008c05070200836102c0c0506028380620040a0042030082204399a004b01410191c14821ccc00a402928018a020d00240010c33021bc8050102a10018a07c20304007101288024107408730439960282040600b102c04080500e0826041b1a004204a08850419041d0110208ab=true)

def pairs : List (ℕ×ℕ) := [(2,9),(2,10),(2,11),(2,12),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8)]
theorem checked : ∀ v∈pairs,¬survives 15 185 (family 15 12 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_2_9
  · exact case_2_10
  · exact case_2_11
  · exact case_2_12
  · exact case_3_3
  · exact case_3_4
  · exact case_3_5
  · exact case_3_6
  · exact case_3_7
  · exact case_3_8

#print axioms checked
end ArvoreDiagonal13Parte3
