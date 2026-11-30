import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked60 : gramPage 60 = true := by decide +kernel
theorem gramChecked61 : gramPage 61 = true := by decide +kernel
theorem gramChecked62 : gramPage 62 = true := by decide +kernel
theorem gramChecked63 : gramPage 63 = true := by decide +kernel
#print axioms gramChecked60

end Erdos142Gram101
