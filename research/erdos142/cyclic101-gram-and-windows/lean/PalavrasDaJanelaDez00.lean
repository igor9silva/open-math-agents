import SaldosDaJanelaDez

namespace Erdos142Window42
open Erdos142Gram101 Erdos142WindowBound Erdos142LocalMoments Erdos142SignedLedger
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem wordPage0 : allN 64 (fun t => wordOK (64*0+t))=true := by decide +kernel
theorem wordPage1 : allN 64 (fun t => wordOK (64*1+t))=true := by decide +kernel
theorem wordPage2 : allN 64 (fun t => wordOK (64*2+t))=true := by decide +kernel
theorem wordPage3 : allN 64 (fun t => wordOK (64*3+t))=true := by decide +kernel
#print axioms wordPage0

end Erdos142Window42
