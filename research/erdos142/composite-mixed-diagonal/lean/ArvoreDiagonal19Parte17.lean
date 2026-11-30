import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal19Parte17
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_7_16 : ¬survives 21 383 (family 21 18 5 7 16) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 7 16) 40 0x2823901289060683634068c188326a98014c0104519300209434c012600c12d60958206e844b9300220684003180309064305f10421c18c110a980308ab0c1c460e4401310300a1853004680a280512074211208a0=true)

private theorem case_7_17 : ¬survives 21 383 (family 21 18 5 7 17) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 7 17) 12 0x282302558110a9802280f82214a03e107a4c01825ac211208a4=true)

private theorem case_7_18 : ¬survives 21 383 (family 21 18 5 7 18) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 7 18) 6 0x12d2088534212600c211208a4=true)

private theorem case_8_8 : ¬survives 21 383 (family 21 18 5 8 8) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 8 8) 1 0x96b=true)

private theorem case_8_9 : ¬survives 21 383 (family 21 18 5 8 9) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 8 9) 33 0x96b4c011a1e82112109c285a822b012d618b71c4406274b0b498022c280427c2112600a04b594134c052600f1034061e93006096b04b58a32411609803206202340518a08cb=true)

private theorem case_8_10 : ¬survives 21 383 (family 21 18 5 8 10) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 8 10) 141 0x9693c21142d4818e2879085c960d91040501f2025843108060089f1c181202c51189803285aa6004610a588508670238c517c308d18399a10850cc305414470c1c881547005086226008e00a40aa4c01825ace086096b38211a19d001c585004b498048b0184806240e822f040f608bf085c96058905e38532c0b0a22c311c482f2805025a4a014188e300898044b0f2780708620c1c4b01c08bc103f025a4a012306224201402460ac681f28048a188607c680c241214024a012402c044f9a094803430561447025ac118810c434068e1ac12d26859340692141300430d504621402480ea584e34068c18890ea9803186a8e36821c028d404b5825a421a640914c011a0185192584e38060c16cb018187d04b49a030313a1892241f8239071a8303f10340c10411c008dd=true)

def pairs : List (ℕ×ℕ) := [(7,16),(7,17),(7,18),(8,8),(8,9),(8,10)]
theorem checked : ∀ v∈pairs,¬survives 21 383 (family 21 18 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_7_16
  · exact case_7_17
  · exact case_7_18
  · exact case_8_8
  · exact case_8_9
  · exact case_8_10

#print axioms checked
end ArvoreDiagonal19Parte17
