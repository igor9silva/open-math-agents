import SomaDaJanelaDez000
import SomaDaJanelaDez008
import SomaDaJanelaDez016
import SomaDaJanelaDez024
import SomaDaJanelaDez032
import SomaDaJanelaDez040
import SomaDaJanelaDez048
import SomaDaJanelaDez056
import SomaDaJanelaDez064
import SomaDaJanelaDez072
import SomaDaJanelaDez080
import SomaDaJanelaDez088
import SomaDaJanelaDez096
import PalavrasDaJanelaDez00
import PalavrasDaJanelaDez04
import PalavrasDaJanelaDez08
import PalavrasDaJanelaDez12

namespace Erdos142Window42
open Finset Erdos142Gram101 Erdos142WindowBound Erdos142LocalMoments Erdos142Reduction Erdos142Gram Erdos142SignedLedger
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
theorem allQ (q : Fin 101) : Erdos142Window42.gramPage q.val=true := by
  obtain ⟨q,hq⟩ := q
  change Erdos142Window42.gramPage q=true
  interval_cases q
  · exact qDone0
  · exact qDone1
  · exact qDone2
  · exact qDone3
  · exact qDone4
  · exact qDone5
  · exact qDone6
  · exact qDone7
  · exact qDone8
  · exact qDone9
  · exact qDone10
  · exact qDone11
  · exact qDone12
  · exact qDone13
  · exact qDone14
  · exact qDone15
  · exact qDone16
  · exact qDone17
  · exact qDone18
  · exact qDone19
  · exact qDone20
  · exact qDone21
  · exact qDone22
  · exact qDone23
  · exact qDone24
  · exact qDone25
  · exact qDone26
  · exact qDone27
  · exact qDone28
  · exact qDone29
  · exact qDone30
  · exact qDone31
  · exact qDone32
  · exact qDone33
  · exact qDone34
  · exact qDone35
  · exact qDone36
  · exact qDone37
  · exact qDone38
  · exact qDone39
  · exact qDone40
  · exact qDone41
  · exact qDone42
  · exact qDone43
  · exact qDone44
  · exact qDone45
  · exact qDone46
  · exact qDone47
  · exact qDone48
  · exact qDone49
  · exact qDone50
  · exact qDone51
  · exact qDone52
  · exact qDone53
  · exact qDone54
  · exact qDone55
  · exact qDone56
  · exact qDone57
  · exact qDone58
  · exact qDone59
  · exact qDone60
  · exact qDone61
  · exact qDone62
  · exact qDone63
  · exact qDone64
  · exact qDone65
  · exact qDone66
  · exact qDone67
  · exact qDone68
  · exact qDone69
  · exact qDone70
  · exact qDone71
  · exact qDone72
  · exact qDone73
  · exact qDone74
  · exact qDone75
  · exact qDone76
  · exact qDone77
  · exact qDone78
  · exact qDone79
  · exact qDone80
  · exact qDone81
  · exact qDone82
  · exact qDone83
  · exact qDone84
  · exact qDone85
  · exact qDone86
  · exact qDone87
  · exact qDone88
  · exact qDone89
  · exact qDone90
  · exact qDone91
  · exact qDone92
  · exact qDone93
  · exact qDone94
  · exact qDone95
  · exact qDone96
  · exact qDone97
  · exact qDone98
  · exact qDone99
  · exact qDone100
theorem allW (p : Fin 16) : allN 64 (fun t => wordOK (64*p.val+t))=true := by
  obtain ⟨p,hp⟩ := p
  change allN 64 (fun t => wordOK (64*p+t))=true
  interval_cases p
  · exact wordPage0
  · exact wordPage1
  · exact wordPage2
  · exact wordPage3
  · exact wordPage4
  · exact wordPage5
  · exact wordPage6
  · exact wordPage7
  · exact wordPage8
  · exact wordPage9
  · exact wordPage10
  · exact wordPage11
  · exact wordPage12
  · exact wordPage13
  · exact wordPage14
  · exact wordPage15


#print axioms allQ
#print axioms allW
end Erdos142Window42
