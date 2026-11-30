import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked24 : gramPage 24 = true := by decide +kernel
theorem gramChecked25 : gramPage 25 = true := by decide +kernel
theorem gramChecked26 : gramPage 26 = true := by decide +kernel
theorem gramChecked27 : gramPage 27 = true := by decide +kernel
#print axioms gramChecked24

end Erdos142Gram101
