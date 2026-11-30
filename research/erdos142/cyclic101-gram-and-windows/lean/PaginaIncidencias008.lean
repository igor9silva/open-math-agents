import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked8 : gramPage 8 = true := by decide +kernel
theorem gramChecked9 : gramPage 9 = true := by decide +kernel
theorem gramChecked10 : gramPage 10 = true := by decide +kernel
theorem gramChecked11 : gramPage 11 = true := by decide +kernel
#print axioms gramChecked8

end Erdos142Gram101
