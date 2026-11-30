import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked72 : gramPage 72 = true := by decide +kernel
theorem gramChecked73 : gramPage 73 = true := by decide +kernel
theorem gramChecked74 : gramPage 74 = true := by decide +kernel
theorem gramChecked75 : gramPage 75 = true := by decide +kernel
#print axioms gramChecked72

end Erdos142Gram101
