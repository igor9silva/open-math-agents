import VerificaPalavraMinima000
import VerificaPalavraMinima001
import VerificaPalavraMinima002
import VerificaPalavraMinima003
import VerificaPalavraMinima004
import VerificaPalavraMinima005
import VerificaPalavraMinima006
import VerificaPalavraMinima007
import VerificaPalavraMinima008
import VerificaPalavraMinima009
import VerificaPalavraMinima010
import VerificaPalavraMinima011
import VerificaPalavraMinima012
import VerificaPalavraMinima013
import VerificaPalavraMinima014
import VerificaPalavraMinima015
import VerificaPalavraMinima016
import VerificaPalavraMinima017
import VerificaPalavraMinima018
import VerificaPalavraMinima019
import VerificaPalavraMinima020
import VerificaPalavraMinima021
import VerificaPalavraMinima022
import VerificaPalavraMinima023
import VerificaPalavraMinima024
import VerificaPalavraMinima025
import VerificaPalavraMinima026
import VerificaPalavraMinima027
import VerificaPalavraMinima028
import VerificaPalavraMinima029
import VerificaPalavraMinima030
import VerificaPalavraMinima031
import VerificaPalavraMinima032
import VerificaPalavraMinima033
import VerificaPalavraMinima034
import VerificaPalavraMinima035
import VerificaPalavraMinima036
import VerificaPalavraMinima037
import VerificaPalavraMinima038
import VerificaPalavraMinima039
import VerificaPalavraMinima040
import VerificaPalavraMinima041
import VerificaPalavraMinima042
import VerificaPalavraMinima043
import VerificaPalavraMinima044
import VerificaPalavraMinima045
import VerificaPalavraMinima046
import VerificaPalavraMinima047
import VerificaPalavraMinima048
import VerificaPalavraMinima049
import VerificaPalavraMinima050
import VerificaPalavraMinima051
import VerificaPalavraMinima052
import VerificaPalavraMinima053
import VerificaPalavraMinima054
import VerificaPalavraMinima055
import VerificaPalavraMinima056
import VerificaPalavraMinima057
import VerificaPalavraMinima058
import VerificaPalavraMinima059
import VerificaPalavraMinima060
import VerificaPalavraMinima061
import VerificaPalavraMinima062
import VerificaPalavraMinima063
import VerificaPalavraMinima064
import VerificaPalavraMinima065
import VerificaPalavraMinima066
import VerificaPalavraMinima067
import VerificaPalavraMinima068
import VerificaPalavraMinima069
import VerificaPalavraMinima070
import VerificaPalavraMinima071
import VerificaPalavraMinima072
import VerificaPalavraMinima073
import VerificaPalavraMinima074
import VerificaPalavraMinima075
import VerificaPalavraMinima076
import VerificaPalavraMinima077
import VerificaPalavraMinima078
import VerificaPalavraMinima079
import VerificaPalavraMinima080
import VerificaPalavraMinima081
import VerificaPalavraMinima082
import VerificaPalavraMinima083
import VerificaPalavraMinima084
import VerificaPalavraMinima085
import VerificaPalavraMinima086
import VerificaPalavraMinima087
import VerificaPalavraMinima088
import VerificaPalavraMinima089
import VerificaPalavraMinima090
import VerificaPalavraMinima091
import VerificaPalavraMinima092
import VerificaPalavraMinima093
import VerificaPalavraMinima094
import VerificaPalavraMinima095
import VerificaPalavraMinima096
import VerificaPalavraMinima097
import VerificaPalavraMinima098
import VerificaPalavraMinima099
import VerificaPalavraMinima100
import VerificaPalavraMinima101
import VerificaPalavraMinima102
import VerificaPalavraMinima103
import VerificaPalavraMinima104
import VerificaPalavraMinima105
import VerificaPalavraMinima106
import VerificaPalavraMinima107
import VerificaPalavraMinima108
import VerificaPalavraMinima109
import VerificaPalavraMinima110
import VerificaPalavraMinima111
import VerificaPalavraMinima112
import VerificaPalavraMinima113
import VerificaPalavraMinima114
import VerificaPalavraMinima115
import VerificaPalavraMinima116
import VerificaPalavraMinima117
import VerificaPalavraMinima118
import VerificaPalavraMinima119
import VerificaPalavraMinima120
import VerificaPalavraMinima121
import VerificaPalavraMinima122
import VerificaPalavraMinima123
import VerificaPalavraMinima124
import VerificaPalavraMinima125
import VerificaPalavraMinima126
import VerificaPalavraMinima127
namespace Erdos142QuarterAtlas
open Finset Erdos142Reduction Erdos142DenseHalves
set_option maxHeartbeats 2700000
theorem allTab10 (p : Fin 128) : canonicalPage 18 7 p.val [false,true,true]=bitmap10 p.val := by
  obtain ⟨p,hp⟩:=p
  change canonicalPage 18 7 p [false,true,true]=bitmap10 p
  interval_cases p
  · exact tab10P0
  · exact tab10P1
  · exact tab10P2
  · exact tab10P3
  · exact tab10P4
  · exact tab10P5
  · exact tab10P6
  · exact tab10P7
  · exact tab10P8
  · exact tab10P9
  · exact tab10P10
  · exact tab10P11
  · exact tab10P12
  · exact tab10P13
  · exact tab10P14
  · exact tab10P15
  · exact tab10P16
  · exact tab10P17
  · exact tab10P18
  · exact tab10P19
  · exact tab10P20
  · exact tab10P21
  · exact tab10P22
  · exact tab10P23
  · exact tab10P24
  · exact tab10P25
  · exact tab10P26
  · exact tab10P27
  · exact tab10P28
  · exact tab10P29
  · exact tab10P30
  · exact tab10P31
  · exact tab10P32
  · exact tab10P33
  · exact tab10P34
  · exact tab10P35
  · exact tab10P36
  · exact tab10P37
  · exact tab10P38
  · exact tab10P39
  · exact tab10P40
  · exact tab10P41
  · exact tab10P42
  · exact tab10P43
  · exact tab10P44
  · exact tab10P45
  · exact tab10P46
  · exact tab10P47
  · exact tab10P48
  · exact tab10P49
  · exact tab10P50
  · exact tab10P51
  · exact tab10P52
  · exact tab10P53
  · exact tab10P54
  · exact tab10P55
  · exact tab10P56
  · exact tab10P57
  · exact tab10P58
  · exact tab10P59
  · exact tab10P60
  · exact tab10P61
  · exact tab10P62
  · exact tab10P63
  · exact tab10P64
  · exact tab10P65
  · exact tab10P66
  · exact tab10P67
  · exact tab10P68
  · exact tab10P69
  · exact tab10P70
  · exact tab10P71
  · exact tab10P72
  · exact tab10P73
  · exact tab10P74
  · exact tab10P75
  · exact tab10P76
  · exact tab10P77
  · exact tab10P78
  · exact tab10P79
  · exact tab10P80
  · exact tab10P81
  · exact tab10P82
  · exact tab10P83
  · exact tab10P84
  · exact tab10P85
  · exact tab10P86
  · exact tab10P87
  · exact tab10P88
  · exact tab10P89
  · exact tab10P90
  · exact tab10P91
  · exact tab10P92
  · exact tab10P93
  · exact tab10P94
  · exact tab10P95
  · exact tab10P96
  · exact tab10P97
  · exact tab10P98
  · exact tab10P99
  · exact tab10P100
  · exact tab10P101
  · exact tab10P102
  · exact tab10P103
  · exact tab10P104
  · exact tab10P105
  · exact tab10P106
  · exact tab10P107
  · exact tab10P108
  · exact tab10P109
  · exact tab10P110
  · exact tab10P111
  · exact tab10P112
  · exact tab10P113
  · exact tab10P114
  · exact tab10P115
  · exact tab10P116
  · exact tab10P117
  · exact tab10P118
  · exact tab10P119
  · exact tab10P120
  · exact tab10P121
  · exact tab10P122
  · exact tab10P123
  · exact tab10P124
  · exact tab10P125
  · exact tab10P126
  · exact tab10P127
theorem inTab10 (A : Finset K) (safe : Free A) (many : 10≤(quarter∩A).card)
    (minimal : ∀ h : Fin 25,quarterWord A≤rotate25 (quarterWord A) h.val) :
    (bitmap10 (quarterWord A/2^18)).testBit (quarterWord A%2^18)=true := by
  have size:=word_bounded A
  have hi : quarterWord A/2^18<128 := by omega
  rw [←allTab10 ⟨_,hi⟩]
  apply actual_row (by decide) [false,true,true] (by decide) A safe _ minimal
  change 16≤(quarter∩A).card+6
  omega
theorem allTab12 (p : Fin 128) : canonicalPage 18 7 p.val [false,false,true]=bitmap12 p.val := by
  obtain ⟨p,hp⟩:=p
  change canonicalPage 18 7 p [false,false,true]=bitmap12 p
  interval_cases p
  · exact tab12P0
  · exact tab12P1
  · exact tab12P2
  · exact tab12P3
  · exact tab12P4
  · exact tab12P5
  · exact tab12P6
  · exact tab12P7
  · exact tab12P8
  · exact tab12P9
  · exact tab12P10
  · exact tab12P11
  · exact tab12P12
  · exact tab12P13
  · exact tab12P14
  · exact tab12P15
  · exact tab12P16
  · exact tab12P17
  · exact tab12P18
  · exact tab12P19
  · exact tab12P20
  · exact tab12P21
  · exact tab12P22
  · exact tab12P23
  · exact tab12P24
  · exact tab12P25
  · exact tab12P26
  · exact tab12P27
  · exact tab12P28
  · exact tab12P29
  · exact tab12P30
  · exact tab12P31
  · exact tab12P32
  · exact tab12P33
  · exact tab12P34
  · exact tab12P35
  · exact tab12P36
  · exact tab12P37
  · exact tab12P38
  · exact tab12P39
  · exact tab12P40
  · exact tab12P41
  · exact tab12P42
  · exact tab12P43
  · exact tab12P44
  · exact tab12P45
  · exact tab12P46
  · exact tab12P47
  · exact tab12P48
  · exact tab12P49
  · exact tab12P50
  · exact tab12P51
  · exact tab12P52
  · exact tab12P53
  · exact tab12P54
  · exact tab12P55
  · exact tab12P56
  · exact tab12P57
  · exact tab12P58
  · exact tab12P59
  · exact tab12P60
  · exact tab12P61
  · exact tab12P62
  · exact tab12P63
  · exact tab12P64
  · exact tab12P65
  · exact tab12P66
  · exact tab12P67
  · exact tab12P68
  · exact tab12P69
  · exact tab12P70
  · exact tab12P71
  · exact tab12P72
  · exact tab12P73
  · exact tab12P74
  · exact tab12P75
  · exact tab12P76
  · exact tab12P77
  · exact tab12P78
  · exact tab12P79
  · exact tab12P80
  · exact tab12P81
  · exact tab12P82
  · exact tab12P83
  · exact tab12P84
  · exact tab12P85
  · exact tab12P86
  · exact tab12P87
  · exact tab12P88
  · exact tab12P89
  · exact tab12P90
  · exact tab12P91
  · exact tab12P92
  · exact tab12P93
  · exact tab12P94
  · exact tab12P95
  · exact tab12P96
  · exact tab12P97
  · exact tab12P98
  · exact tab12P99
  · exact tab12P100
  · exact tab12P101
  · exact tab12P102
  · exact tab12P103
  · exact tab12P104
  · exact tab12P105
  · exact tab12P106
  · exact tab12P107
  · exact tab12P108
  · exact tab12P109
  · exact tab12P110
  · exact tab12P111
  · exact tab12P112
  · exact tab12P113
  · exact tab12P114
  · exact tab12P115
  · exact tab12P116
  · exact tab12P117
  · exact tab12P118
  · exact tab12P119
  · exact tab12P120
  · exact tab12P121
  · exact tab12P122
  · exact tab12P123
  · exact tab12P124
  · exact tab12P125
  · exact tab12P126
  · exact tab12P127
theorem inTab12 (A : Finset K) (safe : Free A) (many : 12≤(quarter∩A).card)
    (minimal : ∀ h : Fin 25,quarterWord A≤rotate25 (quarterWord A) h.val) :
    (bitmap12 (quarterWord A/2^18)).testBit (quarterWord A%2^18)=true := by
  have size:=word_bounded A
  have hi : quarterWord A/2^18<128 := by omega
  rw [←allTab12 ⟨_,hi⟩]
  apply actual_row (by decide) [false,false,true] (by decide) A safe _ minimal
  change 16≤(quarter∩A).card+4
  omega
#print axioms inTab10
#print axioms inTab12
end Erdos142QuarterAtlas
