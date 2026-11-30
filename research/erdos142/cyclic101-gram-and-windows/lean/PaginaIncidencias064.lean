import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked64 : gramPage 64 = true := by decide +kernel
theorem gramChecked65 : gramPage 65 = true := by decide +kernel
theorem gramChecked66 : gramPage 66 = true := by decide +kernel
theorem gramChecked67 : gramPage 67 = true := by decide +kernel
#print axioms gramChecked64

end Erdos142Gram101
