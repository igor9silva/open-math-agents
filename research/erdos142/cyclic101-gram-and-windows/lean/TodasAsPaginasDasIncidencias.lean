import PaginaIncidencias000
import PaginaIncidencias004
import PaginaIncidencias008
import PaginaIncidencias012
import PaginaIncidencias016
import PaginaIncidencias020
import PaginaIncidencias024
import PaginaIncidencias028
import PaginaIncidencias032
import PaginaIncidencias036
import PaginaIncidencias040
import PaginaIncidencias044
import PaginaIncidencias048
import PaginaIncidencias052
import PaginaIncidencias056
import PaginaIncidencias060
import PaginaIncidencias064
import PaginaIncidencias068
import PaginaIncidencias072
import PaginaIncidencias076
import PaginaIncidencias080
import PaginaIncidencias084
import PaginaIncidencias088
import PaginaIncidencias092
import PaginaIncidencias096
import PaginaIncidencias100
import PaginasDasExtensoes

namespace Erdos142Gram101
set_option maxHeartbeats 3500000
theorem allGram (q : Fin 101) : gramPage q.val=true := by
  obtain ⟨q,hq⟩ := q
  change gramPage q=true
  interval_cases q
  · exact gramChecked0
  · exact gramChecked1
  · exact gramChecked2
  · exact gramChecked3
  · exact gramChecked4
  · exact gramChecked5
  · exact gramChecked6
  · exact gramChecked7
  · exact gramChecked8
  · exact gramChecked9
  · exact gramChecked10
  · exact gramChecked11
  · exact gramChecked12
  · exact gramChecked13
  · exact gramChecked14
  · exact gramChecked15
  · exact gramChecked16
  · exact gramChecked17
  · exact gramChecked18
  · exact gramChecked19
  · exact gramChecked20
  · exact gramChecked21
  · exact gramChecked22
  · exact gramChecked23
  · exact gramChecked24
  · exact gramChecked25
  · exact gramChecked26
  · exact gramChecked27
  · exact gramChecked28
  · exact gramChecked29
  · exact gramChecked30
  · exact gramChecked31
  · exact gramChecked32
  · exact gramChecked33
  · exact gramChecked34
  · exact gramChecked35
  · exact gramChecked36
  · exact gramChecked37
  · exact gramChecked38
  · exact gramChecked39
  · exact gramChecked40
  · exact gramChecked41
  · exact gramChecked42
  · exact gramChecked43
  · exact gramChecked44
  · exact gramChecked45
  · exact gramChecked46
  · exact gramChecked47
  · exact gramChecked48
  · exact gramChecked49
  · exact gramChecked50
  · exact gramChecked51
  · exact gramChecked52
  · exact gramChecked53
  · exact gramChecked54
  · exact gramChecked55
  · exact gramChecked56
  · exact gramChecked57
  · exact gramChecked58
  · exact gramChecked59
  · exact gramChecked60
  · exact gramChecked61
  · exact gramChecked62
  · exact gramChecked63
  · exact gramChecked64
  · exact gramChecked65
  · exact gramChecked66
  · exact gramChecked67
  · exact gramChecked68
  · exact gramChecked69
  · exact gramChecked70
  · exact gramChecked71
  · exact gramChecked72
  · exact gramChecked73
  · exact gramChecked74
  · exact gramChecked75
  · exact gramChecked76
  · exact gramChecked77
  · exact gramChecked78
  · exact gramChecked79
  · exact gramChecked80
  · exact gramChecked81
  · exact gramChecked82
  · exact gramChecked83
  · exact gramChecked84
  · exact gramChecked85
  · exact gramChecked86
  · exact gramChecked87
  · exact gramChecked88
  · exact gramChecked89
  · exact gramChecked90
  · exact gramChecked91
  · exact gramChecked92
  · exact gramChecked93
  · exact gramChecked94
  · exact gramChecked95
  · exact gramChecked96
  · exact gramChecked97
  · exact gramChecked98
  · exact gramChecked99
  · exact gramChecked100
theorem allExt (j : Fin 20) : extPage j=true := by
  fin_cases j
  · exact extChecked0
  · exact extChecked1
  · exact extChecked2
  · exact extChecked3
  · exact extChecked4
  · exact extChecked5
  · exact extChecked6
  · exact extChecked7
  · exact extChecked8
  · exact extChecked9
  · exact extChecked10
  · exact extChecked11
  · exact extChecked12
  · exact extChecked13
  · exact extChecked14
  · exact extChecked15
  · exact extChecked16
  · exact extChecked17
  · exact extChecked18
  · exact extChecked19
#print axioms allGram
end Erdos142Gram101
