import VarreduraDeLacunas

namespace Erdos142SmallPlateaus
open Erdos142HoleScan Erdos142Seven
set_option maxRecDepth 80000
set_option maxHeartbeats 5000000

theorem three : r 3 8 ≤ 4 :=
  upper_of_search (t:=3) (by decide) (by decide +kernel)
theorem five : r 5 23 ≤ 16 :=
  upper_of_search (t:=6) (by decide) (by decide +kernel)
#print axioms three
#print axioms five
end Erdos142SmallPlateaus
