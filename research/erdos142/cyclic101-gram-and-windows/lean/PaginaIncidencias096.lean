import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked96 : gramPage 96 = true := by decide +kernel
theorem gramChecked97 : gramPage 97 = true := by decide +kernel
theorem gramChecked98 : gramPage 98 = true := by decide +kernel
theorem gramChecked99 : gramPage 99 = true := by decide +kernel
#print axioms gramChecked96

end Erdos142Gram101
