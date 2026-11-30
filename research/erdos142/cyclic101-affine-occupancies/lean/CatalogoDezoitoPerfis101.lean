import CustoDosPerfisAteDez101

/-! Exact occupancy multisets allowed by the strict quadratic moment
inequality when the four loads are capped at ten. -/
namespace Erdos142ProfileCatalog
open Erdos142QuarterCost
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def catalog : List (List ℕ) :=
  [[0,10,10,10],[1,9,10,10],[2,8,10,10],[2,9,9,10],[3,7,10,10],[3,8,9,10],[3,9,9,9],[4,6,10,10],[4,7,9,10],[5,5,10,10],[1,10,10,10],[2,9,10,10],[3,8,10,10],[3,9,9,10],[4,7,10,10],[4,8,9,10],[4,9,9,9],[5,6,10,10]]

private theorem all_rows : ∀ a b c d : Fin 11,
    a.val+b.val+c.val+d.val=30 ∨ a.val+b.val+c.val+d.val=31 →
    cost a.val b.val c.val d.val < 64-2*((a.val:ℤ)+b.val+c.val+d.val) →
    [a.val,b.val,c.val,d.val].insertionSort (·≤·) ∈ catalog := by decide +kernel

theorem lookup (a b c d : ℕ) (ha : a≤10) (hb : b≤10) (hc : c≤10) (hd : d≤10)
    (n : a+b+c+d=30 ∨ a+b+c+d=31)
    (gap : cost a b c d < 64-2*((a:ℤ)+b+c+d)) :
    [a,b,c,d].insertionSort (·≤·) ∈ catalog :=
  all_rows ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ n gap

theorem count : catalog.length=18 ∧ catalog.Nodup := by decide +kernel
#print axioms lookup
#print axioms count
end Erdos142ProfileCatalog
