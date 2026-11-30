import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal13Parte9
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_7_10 : ¬survives 15 185 (family 15 12 5 7 10) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 7 10) 49 0x303f200f8815850901074082990004d002109c102b061b420c8680304550c084d00220561c2b861e840dc085e0832061bc310e085e10308c10050aa3047042f0e05090301088084e821d410da085e14201000430a6085e1c179205c10bc2045043c1000830be3830=true)

private theorem case_7_11 : ¬survives 15 185 (family 15 12 5 7 11) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 7 11) 31 0x1409090486801044e06224c016089a18309802870ae109924121601cd006085e101c8c0845076285f042f1a00c9064404918200c13410bc38301c1e8417c10dc08ab=true)

private theorem case_7_12 : ¬survives 15 185 (family 15 12 5 7 12) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 7 12) 16 0x30051a00ca048680130049602c10e8600a142a021787060085e1c288e0f420be0870=true)

private theorem case_8_8 : ¬survives 15 185 (family 15 12 5 8 8) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 8 8) 5 0x86e30061802c11564802=true)

private theorem case_8_9 : ¬survives 15 185 (family 15 12 5 8 9) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 8 9) 3 0x21b8605e4802=true)

private theorem case_8_10 : ¬survives 15 185 (family 15 12 5 8 10) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 8 10) 3 0x21b8605e4802=true)

private theorem case_8_11 : ¬survives 15 185 (family 15 12 5 8 11) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 8 11) 3 0x21b8605e4802=true)

private theorem case_8_12 : ¬survives 15 185 (family 15 12 5 8 12) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 8 12) 3 0x6180606a4802=true)

private theorem case_9_9 : ¬survives 15 185 (family 15 12 5 9 9) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 9 9) 0 0x0=true)

private theorem case_9_10 : ¬survives 15 185 (family 15 12 5 9 10) :=
  verify_sound (by decide +kernel : verify 15 185 (family 15 12 5 9 10) 0 0x0=true)

def pairs : List (ℕ×ℕ) := [(7,10),(7,11),(7,12),(8,8),(8,9),(8,10),(8,11),(8,12),(9,9),(9,10)]
theorem checked : ∀ v∈pairs,¬survives 15 185 (family 15 12 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_7_10
  · exact case_7_11
  · exact case_7_12
  · exact case_8_8
  · exact case_8_9
  · exact case_8_10
  · exact case_8_11
  · exact case_8_12
  · exact case_9_9
  · exact case_9_10

#print axioms checked
end ArvoreDiagonal13Parte9
