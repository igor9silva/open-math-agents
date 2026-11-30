import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked56 : gramPage 56 = true := by decide +kernel
theorem gramChecked57 : gramPage 57 = true := by decide +kernel
theorem gramChecked58 : gramPage 58 = true := by decide +kernel
theorem gramChecked59 : gramPage 59 = true := by decide +kernel
#print axioms gramChecked56

end Erdos142Gram101
