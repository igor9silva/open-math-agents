import TestesDoCertificadoCiclico

namespace Erdos142Gram101
set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem corrChecked : correlationTest=true := by decide +kernel
theorem tailChecked : tailBalance=true := by decide +kernel
theorem extChecked0 : extPage 0=true := by decide +kernel
theorem extChecked1 : extPage 1=true := by decide +kernel
theorem extChecked2 : extPage 2=true := by decide +kernel
theorem extChecked3 : extPage 3=true := by decide +kernel
theorem extChecked4 : extPage 4=true := by decide +kernel
theorem extChecked5 : extPage 5=true := by decide +kernel
theorem extChecked6 : extPage 6=true := by decide +kernel
theorem extChecked7 : extPage 7=true := by decide +kernel
theorem extChecked8 : extPage 8=true := by decide +kernel
theorem extChecked9 : extPage 9=true := by decide +kernel
theorem extChecked10 : extPage 10=true := by decide +kernel
theorem extChecked11 : extPage 11=true := by decide +kernel
theorem extChecked12 : extPage 12=true := by decide +kernel
theorem extChecked13 : extPage 13=true := by decide +kernel
theorem extChecked14 : extPage 14=true := by decide +kernel
theorem extChecked15 : extPage 15=true := by decide +kernel
theorem extChecked16 : extPage 16=true := by decide +kernel
theorem extChecked17 : extPage 17=true := by decide +kernel
theorem extChecked18 : extPage 18=true := by decide +kernel
theorem extChecked19 : extPage 19=true := by decide +kernel
#print axioms tailChecked

end Erdos142Gram101
