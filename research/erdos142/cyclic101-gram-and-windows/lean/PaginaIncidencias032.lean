import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked32 : gramPage 32 = true := by decide +kernel
theorem gramChecked33 : gramPage 33 = true := by decide +kernel
theorem gramChecked34 : gramPage 34 = true := by decide +kernel
theorem gramChecked35 : gramPage 35 = true := by decide +kernel
#print axioms gramChecked32

end Erdos142Gram101
