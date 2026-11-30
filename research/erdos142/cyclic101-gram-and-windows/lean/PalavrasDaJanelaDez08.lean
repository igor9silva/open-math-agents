import SaldosDaJanelaDez

namespace Erdos142Window42
open Erdos142Gram101 Erdos142WindowBound Erdos142LocalMoments Erdos142SignedLedger
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem wordPage8 : allN 64 (fun t => wordOK (64*8+t))=true := by decide +kernel
theorem wordPage9 : allN 64 (fun t => wordOK (64*9+t))=true := by decide +kernel
theorem wordPage10 : allN 64 (fun t => wordOK (64*10+t))=true := by decide +kernel
theorem wordPage11 : allN 64 (fun t => wordOK (64*11+t))=true := by decide +kernel
#print axioms wordPage8

end Erdos142Window42
