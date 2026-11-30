import OpcoesDasFaixas

namespace Erdos142DomainProof.P11
set_option maxHeartbeats 0
set_option maxRecDepth 150000

theorem case_9_9 : ¬survives 11 113 (rowFamily 11 10 9 9) :=
  verify_sound (by decide +kernel : verify 11 113 (rowFamily 11 10 9 9) 10 0x20a058012c008a0ccb00458012c01080f8b0060867=true)

theorem case_9_10 : ¬survives 11 113 (rowFamily 11 10 9 10) :=
  verify_sound (by decide +kernel : verify 11 113 (rowFamily 11 10 9 10) 54 0xb00258022c0096008b00658012c0116004b00458032c0096008b00258022c0196004b00458012c011600cb002382720109600c705658012c0086138b006382b2c0104140b002500c2c0102198b00258022c0096004506658020c2910064a01610502c0104154b0062042240892048a0123032=true)

theorem case_10_10 : ¬survives 11 113 (rowFamily 11 10 10 10) :=
  verify_sound (by decide +kernel : verify 11 113 (rowFamily 11 10 10 10) 9 0x8652c009600430a458022c009600870565803=true)

#print axioms case_10_10
end Erdos142DomainProof.P11
