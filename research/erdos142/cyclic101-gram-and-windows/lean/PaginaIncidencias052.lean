import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked52 : gramPage 52 = true := by decide +kernel
theorem gramChecked53 : gramPage 53 = true := by decide +kernel
theorem gramChecked54 : gramPage 54 = true := by decide +kernel
theorem gramChecked55 : gramPage 55 = true := by decide +kernel
#print axioms gramChecked52

end Erdos142Gram101
