import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked48 : gramPage 48 = true := by decide +kernel
theorem gramChecked49 : gramPage 49 = true := by decide +kernel
theorem gramChecked50 : gramPage 50 = true := by decide +kernel
theorem gramChecked51 : gramPage 51 = true := by decide +kernel
#print axioms gramChecked48

end Erdos142Gram101
