import DominiosDoTracoNormalizado

open Erdos142DomainProof Erdos142CompositeFinite
namespace ArvoreDiagonal19Parte2
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private theorem case_2_11 : ¬survives 21 383 (family 21 18 5 2 11) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 2 11) 55 0x1a1b8616010c44c018206c21888808040d84310104698031c0384088900a10c4440404088a0026823081b8e1f861de4884245d82374605420070812823589176301e141892018300240084c00940a811ba08d6245d9407c203270144c0084090107238cb047c02374d0e25072086f823d01070096b=true)

private theorem case_2_12 : ¬survives 21 383 (family 21 18 5 2 12) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 2 12) 26 0x31985801081304098b01278223041860dc4028182644102600cb00650044c00882f4c09638921c1896100107658410877024241070096b=true)

private theorem case_2_13 : ¬survives 21 383 (family 21 18 5 2 13) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 2 13) 22 0x8198582b048282095300410262802820f4914e684d382d922dc810420f004909610021dc50b408838246812d6083c=true)

private theorem case_2_14 : ¬survives 21 383 (family 21 18 5 2 14) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 2 14) 4 0xc16080e4107e604d=true)

private theorem case_3_6 : ¬survives 21 383 (family 21 18 5 3 6) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 3 6) 1 0x969=true)

private theorem case_3_7 : ¬survives 21 383 (family 21 18 5 3 7) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 3 7) 1 0x969=true)

private theorem case_3_8 : ¬survives 21 383 (family 21 18 5 3 8) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 3 8) 1 0x96b=true)

private theorem case_3_9 : ¬survives 21 383 (family 21 18 5 3 9) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 3 9) 11 0x25ac12d6096b2c432600c216e40942c38942d8109008cb=true)

private theorem case_3_10 : ¬survives 21 383 (family 21 18 5 3 10) :=
  verify_sound (by decide +kernel : verify 21 383 (family 21 18 5 3 10) 51 0x6090800e5813480b8e0b88034103404b48a0d9200c3071202a961e4800e584d0864822fc31a058860862882ad300220392007240583058183f4c01961e0616828973437101c4316e096b0c0f26008b01898032c42062d4316e40780c22062d810a4303e142384320109008dd=true)

def pairs : List (ℕ×ℕ) := [(2,11),(2,12),(2,13),(2,14),(3,6),(3,7),(3,8),(3,9),(3,10)]
theorem checked : ∀ v∈pairs,¬survives 21 383 (family 21 18 5 v.1 v.2) := by
  intro v h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case_2_11
  · exact case_2_12
  · exact case_2_13
  · exact case_2_14
  · exact case_3_6
  · exact case_3_7
  · exact case_3_8
  · exact case_3_9
  · exact case_3_10

#print axioms checked
end ArvoreDiagonal19Parte2
