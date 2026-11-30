import SaldosDaJanelaDez

namespace Erdos142Window42
open Erdos142Gram101 Erdos142WindowBound Erdos142LocalMoments Erdos142SignedLedger
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem wordPage4 : allN 64 (fun t => wordOK (64*4+t))=true := by decide +kernel
theorem wordPage5 : allN 64 (fun t => wordOK (64*5+t))=true := by decide +kernel
theorem wordPage6 : allN 64 (fun t => wordOK (64*6+t))=true := by decide +kernel
theorem wordPage7 : allN 64 (fun t => wordOK (64*7+t))=true := by decide +kernel
#print axioms wordPage4

end Erdos142Window42
