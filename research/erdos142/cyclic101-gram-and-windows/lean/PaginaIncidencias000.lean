import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked0 : gramPage 0 = true := by decide +kernel
theorem gramChecked1 : gramPage 1 = true := by decide +kernel
theorem gramChecked2 : gramPage 2 = true := by decide +kernel
theorem gramChecked3 : gramPage 3 = true := by decide +kernel
#print axioms gramChecked0

end Erdos142Gram101
