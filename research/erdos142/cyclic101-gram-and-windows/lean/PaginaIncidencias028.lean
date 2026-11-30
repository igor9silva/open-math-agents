import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked28 : gramPage 28 = true := by decide +kernel
theorem gramChecked29 : gramPage 29 = true := by decide +kernel
theorem gramChecked30 : gramPage 30 = true := by decide +kernel
theorem gramChecked31 : gramPage 31 = true := by decide +kernel
#print axioms gramChecked28

end Erdos142Gram101
