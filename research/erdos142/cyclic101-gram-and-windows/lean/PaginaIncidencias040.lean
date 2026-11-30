import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked40 : gramPage 40 = true := by decide +kernel
theorem gramChecked41 : gramPage 41 = true := by decide +kernel
theorem gramChecked42 : gramPage 42 = true := by decide +kernel
theorem gramChecked43 : gramPage 43 = true := by decide +kernel
#print axioms gramChecked40

end Erdos142Gram101
