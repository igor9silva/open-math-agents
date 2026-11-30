import UnicoTrintaL000
import UnicoTrintaL016
import UnicoTrintaL032
import UnicoTrintaL048
import UnicoTrintaL064
import UnicoTrintaL080
import UnicoTrintaL096
import CapacidadeQ5603123
namespace UnicaExtensaoDeTrinta
open Erdos142ParallelColors CoresExcecaoTrinta Erdos142Reduction Erdos142QuarterAtlas Erdos142SquareExamples Finset
set_option maxHeartbeats 0
set_option maxRecDepth 150000
def exampleCode : ℕ := 0x1a9310c897388000340b11000a
theorem rows (i : Fin 101) : row cases_ lanes origin cap i.val := by
  obtain ⟨i,hi⟩:=i
  change row cases_ lanes origin cap i
  interval_cases i
  · exact UnicoTrintaL000.r0
  · exact UnicoTrintaL000.r1
  · exact UnicoTrintaL000.r2
  · exact UnicoTrintaL000.r3
  · exact UnicoTrintaL000.r4
  · exact UnicoTrintaL000.r5
  · exact UnicoTrintaL000.r6
  · exact UnicoTrintaL000.r7
  · exact UnicoTrintaL000.r8
  · exact UnicoTrintaL000.r9
  · exact UnicoTrintaL000.r10
  · exact UnicoTrintaL000.r11
  · exact UnicoTrintaL000.r12
  · exact UnicoTrintaL000.r13
  · exact UnicoTrintaL000.r14
  · exact UnicoTrintaL000.r15
  · exact UnicoTrintaL016.r16
  · exact UnicoTrintaL016.r17
  · exact UnicoTrintaL016.r18
  · exact UnicoTrintaL016.r19
  · exact UnicoTrintaL016.r20
  · exact UnicoTrintaL016.r21
  · exact UnicoTrintaL016.r22
  · exact UnicoTrintaL016.r23
  · exact UnicoTrintaL016.r24
  · exact UnicoTrintaL016.r25
  · exact UnicoTrintaL016.r26
  · exact UnicoTrintaL016.r27
  · exact UnicoTrintaL016.r28
  · exact UnicoTrintaL016.r29
  · exact UnicoTrintaL016.r30
  · exact UnicoTrintaL016.r31
  · exact UnicoTrintaL032.r32
  · exact UnicoTrintaL032.r33
  · exact UnicoTrintaL032.r34
  · exact UnicoTrintaL032.r35
  · exact UnicoTrintaL032.r36
  · exact UnicoTrintaL032.r37
  · exact UnicoTrintaL032.r38
  · exact UnicoTrintaL032.r39
  · exact UnicoTrintaL032.r40
  · exact UnicoTrintaL032.r41
  · exact UnicoTrintaL032.r42
  · exact UnicoTrintaL032.r43
  · exact UnicoTrintaL032.r44
  · exact UnicoTrintaL032.r45
  · exact UnicoTrintaL032.r46
  · exact UnicoTrintaL032.r47
  · exact UnicoTrintaL048.r48
  · exact UnicoTrintaL048.r49
  · exact UnicoTrintaL048.r50
  · exact UnicoTrintaL048.r51
  · exact UnicoTrintaL048.r52
  · exact UnicoTrintaL048.r53
  · exact UnicoTrintaL048.r54
  · exact UnicoTrintaL048.r55
  · exact UnicoTrintaL048.r56
  · exact UnicoTrintaL048.r57
  · exact UnicoTrintaL048.r58
  · exact UnicoTrintaL048.r59
  · exact UnicoTrintaL048.r60
  · exact UnicoTrintaL048.r61
  · exact UnicoTrintaL048.r62
  · exact UnicoTrintaL048.r63
  · exact UnicoTrintaL064.r64
  · exact UnicoTrintaL064.r65
  · exact UnicoTrintaL064.r66
  · exact UnicoTrintaL064.r67
  · exact UnicoTrintaL064.r68
  · exact UnicoTrintaL064.r69
  · exact UnicoTrintaL064.r70
  · exact UnicoTrintaL064.r71
  · exact UnicoTrintaL064.r72
  · exact UnicoTrintaL064.r73
  · exact UnicoTrintaL064.r74
  · exact UnicoTrintaL064.r75
  · exact UnicoTrintaL064.r76
  · exact UnicoTrintaL064.r77
  · exact UnicoTrintaL064.r78
  · exact UnicoTrintaL064.r79
  · exact UnicoTrintaL080.r80
  · exact UnicoTrintaL080.r81
  · exact UnicoTrintaL080.r82
  · exact UnicoTrintaL080.r83
  · exact UnicoTrintaL080.r84
  · exact UnicoTrintaL080.r85
  · exact UnicoTrintaL080.r86
  · exact UnicoTrintaL080.r87
  · exact UnicoTrintaL080.r88
  · exact UnicoTrintaL080.r89
  · exact UnicoTrintaL080.r90
  · exact UnicoTrintaL080.r91
  · exact UnicoTrintaL080.r92
  · exact UnicoTrintaL080.r93
  · exact UnicoTrintaL080.r94
  · exact UnicoTrintaL080.r95
  · exact UnicoTrintaL096.r96
  · exact UnicoTrintaL096.r97
  · exact UnicoTrintaL096.r98
  · exact UnicoTrintaL096.r99
  · exact UnicoTrintaL096.r100

theorem unique_extension {A : Finset G} (safe : Free A) (core_ : core 5603123⊆A) (large : 30≤A.card) :
    A=decoded exampleCode := by
  have root : ∀ x : G,origin.testBit x.val=true → x∈core 5603123 := by decide +kernel
  have exception : ∀ x : G,x∈decoded exampleCode → (permits cases_ origin x true).testBit 0=true := by decide +kernel
  have alt:=one_exception (S:=decoded exampleCode) (by decide +kernel : lanes.ones ||| 1=2^cases_.size-1)
    rows (fun x hx => core_ (root x hx)) safe exception
  have upper:=CapacidadeQ5603123.upper safe core_
  have size : (decoded exampleCode).card=30 := by decide +kernel
  rcases alt with small|contained
  · change A.card≤29 at small;omega
  · exact (Finset.eq_of_subset_of_card_le contained (by omega)).symm
#print axioms unique_extension
end UnicaExtensaoDeTrinta
