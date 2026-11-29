import OrbitasDaSegundaRaiz
import Nucleo30Result

namespace Erdos142SecondCore
theorem all_5050 : copies.card=5050 ∧ ∀ C∈copies,IsGreatest (Erdos142CoreCapacity.feasible C) 30 := by
  exact every_exact (show IsGreatest (Erdos142CoreCapacity.feasible secondCore) 30 from Nucleo30Result.exact_capacity)
#print axioms all_5050
end Erdos142SecondCore
