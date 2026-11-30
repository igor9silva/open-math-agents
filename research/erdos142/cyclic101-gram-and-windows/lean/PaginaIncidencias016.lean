import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked16 : gramPage 16 = true := by decide +kernel
theorem gramChecked17 : gramPage 17 = true := by decide +kernel
theorem gramChecked18 : gramPage 18 = true := by decide +kernel
theorem gramChecked19 : gramPage 19 = true := by decide +kernel
#print axioms gramChecked16

end Erdos142Gram101
