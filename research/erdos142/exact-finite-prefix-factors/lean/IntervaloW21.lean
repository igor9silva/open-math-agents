import WagstaffAte20

namespace Erdos142Wagstaff
open Erdos142IntervalSearch
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private theorem excludes21 : walk (prior 21) (width 21-1) 21 [] 0=true := by decide +kernel

theorem ready22 : Valid (prior 22) := extend 21 ready21 excludes21

#print axioms ready22
end Erdos142Wagstaff
