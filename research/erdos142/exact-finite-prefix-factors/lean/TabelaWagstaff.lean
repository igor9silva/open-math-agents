import TabelaLarguras

/-! Numerical entries through r₄(52) are due to S. S. Wagstaff, 1972.
Each upper bound is reconstructed from shorter, already verified widths. -/
namespace Erdos142Wagstaff
open Erdos142FiberBounds Erdos142IntervalSearch
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def width (k : ℕ) := (#[0,1,2,3,5,6,8,9,10,13,15,17,19,21,23,25,27,28,30,33,34,37,40,43,45,48,50,53] : Array ℕ).getD k 0

def prior (k j : ℕ) := if j<k then width j else 0

theorem base : Valid (prior 1) := by
  intro j n _
  by_cases z : j=0
  · subst j
    exact Nat.zero_le _
  · simp [prior,show ¬j<1 by omega]

theorem extend (k : ℕ) (prev : Valid (prior k))
    (pass : walk (prior k) (width k-1) k [] 0=true) : Valid (prior (k+1)) := by
  intro j n possible
  by_cases earlier : j<k
  · simpa [prior,earlier,show j<k+1 by omega] using prev j n possible
  by_cases current : j=k
  · subst j
    simp only [prior,Nat.lt_succ_self,if_pos]
    by_contra! short
    obtain ⟨A,sub,free,sz⟩ := range_attained n
    have limit : r4 n≤r4 (width k-1) := sz ▸ range_le (sub.trans (Finset.range_mono (by omega))) free
    exact (Nat.not_le_of_gt (exclude prev _ _ pass)) (possible.trans limit)
  · simp [prior,show ¬j<k+1 by omega]

end Erdos142Wagstaff
