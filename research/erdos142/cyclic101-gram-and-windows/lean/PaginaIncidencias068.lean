import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked68 : gramPage 68 = true := by decide +kernel
theorem gramChecked69 : gramPage 69 = true := by decide +kernel
theorem gramChecked70 : gramPage 70 = true := by decide +kernel
theorem gramChecked71 : gramPage 71 = true := by decide +kernel
#print axioms gramChecked68

end Erdos142Gram101
