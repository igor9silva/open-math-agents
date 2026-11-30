import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked92 : gramPage 92 = true := by decide +kernel
theorem gramChecked93 : gramPage 93 = true := by decide +kernel
theorem gramChecked94 : gramPage 94 = true := by decide +kernel
theorem gramChecked95 : gramPage 95 = true := by decide +kernel
#print axioms gramChecked92

end Erdos142Gram101
