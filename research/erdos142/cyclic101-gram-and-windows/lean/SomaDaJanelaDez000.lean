import SaldosDaJanelaDez

namespace Erdos142Window42
open Erdos142Gram101 Erdos142WindowBound Erdos142LocalMoments Erdos142SignedLedger
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem qDone0 : Erdos142Window42.gramPage 0=true := by decide +kernel
theorem qDone1 : Erdos142Window42.gramPage 1=true := by decide +kernel
theorem qDone2 : Erdos142Window42.gramPage 2=true := by decide +kernel
theorem qDone3 : Erdos142Window42.gramPage 3=true := by decide +kernel
theorem qDone4 : Erdos142Window42.gramPage 4=true := by decide +kernel
theorem qDone5 : Erdos142Window42.gramPage 5=true := by decide +kernel
theorem qDone6 : Erdos142Window42.gramPage 6=true := by decide +kernel
theorem qDone7 : Erdos142Window42.gramPage 7=true := by decide +kernel
#print axioms qDone0

end Erdos142Window42
