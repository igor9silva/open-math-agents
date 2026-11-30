import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked4 : gramPage 4 = true := by decide +kernel
theorem gramChecked5 : gramPage 5 = true := by decide +kernel
theorem gramChecked6 : gramPage 6 = true := by decide +kernel
theorem gramChecked7 : gramPage 7 = true := by decide +kernel
#print axioms gramChecked4

end Erdos142Gram101
