import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal19Parte21
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_8_17 : ¬survives 21 383 (family 21 18 5 8 17) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 8 17) 17 0x288c183882558620618990c9a022613004501f30061416890b610894c01825ac213808b7=true)

private theorem case_8_18 : ¬survives 21 383 (family 21 18 5 8 18) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 8 18) 12 0x1c23940d0113098022823881a0709e10a34c0104225300608b8=true)

private theorem case_9_9 : ¬survives 21 383 (family 21 18 5 9 9) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 9 9) 17 0x96b4c01101e070b6109c285a82335300608af4c019a1e93006687a4c0116034d0dc08cb=true)

private theorem case_9_10 : ¬survives 21 383 (family 21 18 5 9 10) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 9 10) 89 0x96920519813c814698014c018a35c11a058994c01a00c8e03c096b440c0a348c09e98011c5022070e01608e31c6a025ac51b8980238338a22c60ee096b1c58121011032486524200c1c490ca980304b49210060e0384f282b9217412d6900e280f120c012d608ac342c8e13c511628d404b5825ac12d230b40c5a9e11cb12220b13417022bc90ca5009143c1e11cd0ce28d24c010e19c12d240784c011015470a830712c0b0a3493004188b183c0e14c2146288b1c6a081f011c008dd=true)

private theorem case_9_11 : ¬survives 21 383 (family 21 18 5 9 11) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 9 11) 73 0x38d61c678c354815098030862102c4719e30ed4807043c471bc784204700c3acd0dc703a08729c051201c9803480722070e02830eb1c7484324c09e8818283a9c16cd0bc8820086988298216e7067341712230d0f46875383392090313c485d24381603060e4385424381a035201c10df04560a1f0903a68470c71a6008e0ce409634170a22c81bc682e0c5a9214c90a838f0103e023e011e8096b=true)

def pairs : List (ℕ×ℕ) := [(8,17),(8,18),(9,9),(9,10),(9,11)]
theorem checked : ∀ v∈pairs,¬survives 21 383 (family 21 18 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact case_8_17
  · exact case_8_18
  · exact case_9_9
  · exact case_9_10
  · exact case_9_11

#print axioms checked
end ArvoreDiagonal19Parte21
