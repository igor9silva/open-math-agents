import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked12 : gramPage 12 = true := by decide +kernel
theorem gramChecked13 : gramPage 13 = true := by decide +kernel
theorem gramChecked14 : gramPage 14 = true := by decide +kernel
theorem gramChecked15 : gramPage 15 = true := by decide +kernel
#print axioms gramChecked12

end Erdos142Gram101
