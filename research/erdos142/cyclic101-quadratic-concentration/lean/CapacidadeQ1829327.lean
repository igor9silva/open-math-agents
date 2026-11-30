import CoresQ1829327P000
import CoresQ1829327P008
import CoresQ1829327P016
import CoresQ1829327P024
import CoresQ1829327P032
import CoresQ1829327P040
import CoresQ1829327P048
import CoresQ1829327P056
import CoresQ1829327P064
import CoresQ1829327P072
import CoresQ1829327P080
import CoresQ1829327P088
import CoresQ1829327P096
import CatalogoDoQuarto
import ExemplosEmPalavras101
namespace CapacidadeQ1829327
open Erdos142ParallelColors LoteQuarto1829327 Erdos142Reduction Erdos142QuarterAtlas Erdos142SquareExamples Finset
set_option maxHeartbeats 7000000
set_option maxRecDepth 75000
theorem rows (i : Fin 101) : row cases_ lanes origin cap i.val := by
  obtain ⟨i,hi⟩:=i
  change row cases_ lanes origin cap i
  interval_cases i
  · exact CoresQ1829327P000.r0
  · exact CoresQ1829327P000.r1
  · exact CoresQ1829327P000.r2
  · exact CoresQ1829327P000.r3
  · exact CoresQ1829327P000.r4
  · exact CoresQ1829327P000.r5
  · exact CoresQ1829327P000.r6
  · exact CoresQ1829327P000.r7
  · exact CoresQ1829327P008.r8
  · exact CoresQ1829327P008.r9
  · exact CoresQ1829327P008.r10
  · exact CoresQ1829327P008.r11
  · exact CoresQ1829327P008.r12
  · exact CoresQ1829327P008.r13
  · exact CoresQ1829327P008.r14
  · exact CoresQ1829327P008.r15
  · exact CoresQ1829327P016.r16
  · exact CoresQ1829327P016.r17
  · exact CoresQ1829327P016.r18
  · exact CoresQ1829327P016.r19
  · exact CoresQ1829327P016.r20
  · exact CoresQ1829327P016.r21
  · exact CoresQ1829327P016.r22
  · exact CoresQ1829327P016.r23
  · exact CoresQ1829327P024.r24
  · exact CoresQ1829327P024.r25
  · exact CoresQ1829327P024.r26
  · exact CoresQ1829327P024.r27
  · exact CoresQ1829327P024.r28
  · exact CoresQ1829327P024.r29
  · exact CoresQ1829327P024.r30
  · exact CoresQ1829327P024.r31
  · exact CoresQ1829327P032.r32
  · exact CoresQ1829327P032.r33
  · exact CoresQ1829327P032.r34
  · exact CoresQ1829327P032.r35
  · exact CoresQ1829327P032.r36
  · exact CoresQ1829327P032.r37
  · exact CoresQ1829327P032.r38
  · exact CoresQ1829327P032.r39
  · exact CoresQ1829327P040.r40
  · exact CoresQ1829327P040.r41
  · exact CoresQ1829327P040.r42
  · exact CoresQ1829327P040.r43
  · exact CoresQ1829327P040.r44
  · exact CoresQ1829327P040.r45
  · exact CoresQ1829327P040.r46
  · exact CoresQ1829327P040.r47
  · exact CoresQ1829327P048.r48
  · exact CoresQ1829327P048.r49
  · exact CoresQ1829327P048.r50
  · exact CoresQ1829327P048.r51
  · exact CoresQ1829327P048.r52
  · exact CoresQ1829327P048.r53
  · exact CoresQ1829327P048.r54
  · exact CoresQ1829327P048.r55
  · exact CoresQ1829327P056.r56
  · exact CoresQ1829327P056.r57
  · exact CoresQ1829327P056.r58
  · exact CoresQ1829327P056.r59
  · exact CoresQ1829327P056.r60
  · exact CoresQ1829327P056.r61
  · exact CoresQ1829327P056.r62
  · exact CoresQ1829327P056.r63
  · exact CoresQ1829327P064.r64
  · exact CoresQ1829327P064.r65
  · exact CoresQ1829327P064.r66
  · exact CoresQ1829327P064.r67
  · exact CoresQ1829327P064.r68
  · exact CoresQ1829327P064.r69
  · exact CoresQ1829327P064.r70
  · exact CoresQ1829327P064.r71
  · exact CoresQ1829327P072.r72
  · exact CoresQ1829327P072.r73
  · exact CoresQ1829327P072.r74
  · exact CoresQ1829327P072.r75
  · exact CoresQ1829327P072.r76
  · exact CoresQ1829327P072.r77
  · exact CoresQ1829327P072.r78
  · exact CoresQ1829327P072.r79
  · exact CoresQ1829327P080.r80
  · exact CoresQ1829327P080.r81
  · exact CoresQ1829327P080.r82
  · exact CoresQ1829327P080.r83
  · exact CoresQ1829327P080.r84
  · exact CoresQ1829327P080.r85
  · exact CoresQ1829327P080.r86
  · exact CoresQ1829327P080.r87
  · exact CoresQ1829327P088.r88
  · exact CoresQ1829327P088.r89
  · exact CoresQ1829327P088.r90
  · exact CoresQ1829327P088.r91
  · exact CoresQ1829327P088.r92
  · exact CoresQ1829327P088.r93
  · exact CoresQ1829327P088.r94
  · exact CoresQ1829327P088.r95
  · exact CoresQ1829327P096.r96
  · exact CoresQ1829327P096.r97
  · exact CoresQ1829327P096.r98
  · exact CoresQ1829327P096.r99
  · exact CoresQ1829327P096.r100

theorem upper {A : Finset G} (free : Free A) (contains_ : core 1829327 ⊆ A) : A.card ≤ 29 := by
  have code : ∀ x : G,origin.testBit x.val=true → x∈core 1829327 := by decide +kernel
  exact unrestricted (by decide +kernel) rows free (fun x hx => contains_ (code x hx))

theorem exact_capacity : IsGreatest {n : ℕ | ∃ A : Finset G,core 1829327⊆A ∧ Free A ∧ A.card=n} 29 := by
  constructor
  · exact ⟨decoded 0x600b396900150002004433837,by decide +kernel,decode_free (by decide +kernel),by decide +kernel⟩
  · rintro _ ⟨A,h,g,rfl⟩;exact upper g h
#print axioms exact_capacity
end CapacidadeQ1829327
