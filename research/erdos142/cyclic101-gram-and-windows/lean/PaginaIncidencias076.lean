import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked76 : gramPage 76 = true := by decide +kernel
theorem gramChecked77 : gramPage 77 = true := by decide +kernel
theorem gramChecked78 : gramPage 78 = true := by decide +kernel
theorem gramChecked79 : gramPage 79 = true := by decide +kernel
#print axioms gramChecked76

end Erdos142Gram101
