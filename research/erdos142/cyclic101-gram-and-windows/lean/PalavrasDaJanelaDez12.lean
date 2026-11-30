import SaldosDaJanelaDez

namespace Erdos142Window42
open Erdos142Gram101 Erdos142WindowBound Erdos142LocalMoments Erdos142SignedLedger
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem wordPage12 : allN 64 (fun t => wordOK (64*12+t))=true := by decide +kernel
theorem wordPage13 : allN 64 (fun t => wordOK (64*13+t))=true := by decide +kernel
theorem wordPage14 : allN 64 (fun t => wordOK (64*14+t))=true := by decide +kernel
theorem wordPage15 : allN 64 (fun t => wordOK (64*15+t))=true := by decide +kernel
#print axioms wordPage12

end Erdos142Window42
