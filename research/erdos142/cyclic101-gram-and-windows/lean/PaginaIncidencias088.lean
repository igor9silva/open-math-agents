import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked88 : gramPage 88 = true := by decide +kernel
theorem gramChecked89 : gramPage 89 = true := by decide +kernel
theorem gramChecked90 : gramPage 90 = true := by decide +kernel
theorem gramChecked91 : gramPage 91 = true := by decide +kernel
#print axioms gramChecked88

end Erdos142Gram101
