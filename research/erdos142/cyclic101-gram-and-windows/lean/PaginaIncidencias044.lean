import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked44 : gramPage 44 = true := by decide +kernel
theorem gramChecked45 : gramPage 45 = true := by decide +kernel
theorem gramChecked46 : gramPage 46 = true := by decide +kernel
theorem gramChecked47 : gramPage 47 = true := by decide +kernel
#print axioms gramChecked44

end Erdos142Gram101
