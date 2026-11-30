import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem gramChecked100 : gramPage 100 = true := by decide +kernel
#print axioms gramChecked100

end Erdos142Gram101
