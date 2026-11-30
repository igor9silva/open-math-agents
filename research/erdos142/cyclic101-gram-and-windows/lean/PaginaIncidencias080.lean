import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked80 : gramPage 80 = true := by decide +kernel
theorem gramChecked81 : gramPage 81 = true := by decide +kernel
theorem gramChecked82 : gramPage 82 = true := by decide +kernel
theorem gramChecked83 : gramPage 83 = true := by decide +kernel
#print axioms gramChecked80

end Erdos142Gram101
