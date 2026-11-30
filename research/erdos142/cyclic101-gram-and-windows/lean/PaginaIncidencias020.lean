import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked20 : gramPage 20 = true := by decide +kernel
theorem gramChecked21 : gramPage 21 = true := by decide +kernel
theorem gramChecked22 : gramPage 22 = true := by decide +kernel
theorem gramChecked23 : gramPage 23 = true := by decide +kernel
#print axioms gramChecked20

end Erdos142Gram101
