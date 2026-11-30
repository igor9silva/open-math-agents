import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked36 : gramPage 36 = true := by decide +kernel
theorem gramChecked37 : gramPage 37 = true := by decide +kernel
theorem gramChecked38 : gramPage 38 = true := by decide +kernel
theorem gramChecked39 : gramPage 39 = true := by decide +kernel
#print axioms gramChecked36

end Erdos142Gram101
