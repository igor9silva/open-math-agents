import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked84 : gramPage 84 = true := by decide +kernel
theorem gramChecked85 : gramPage 85 = true := by decide +kernel
theorem gramChecked86 : gramPage 86 = true := by decide +kernel
theorem gramChecked87 : gramPage 87 = true := by decide +kernel
#print axioms gramChecked84

end Erdos142Gram101
