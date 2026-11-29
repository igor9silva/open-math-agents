import TabelaWagstaff

namespace Erdos142Wagstaff
open Erdos142IntervalSearch
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private theorem excludes1 : walk (prior 1) (width 1-1) 1 [] 0=true := by decide +kernel
theorem ready2 : Valid (prior 2) := extend 1 base excludes1

private theorem excludes2 : walk (prior 2) (width 2-1) 2 [] 0=true := by decide +kernel
theorem ready3 : Valid (prior 3) := extend 2 ready2 excludes2

private theorem excludes3 : walk (prior 3) (width 3-1) 3 [] 0=true := by decide +kernel
theorem ready4 : Valid (prior 4) := extend 3 ready3 excludes3

private theorem excludes4 : walk (prior 4) (width 4-1) 4 [] 0=true := by decide +kernel
theorem ready5 : Valid (prior 5) := extend 4 ready4 excludes4

private theorem excludes5 : walk (prior 5) (width 5-1) 5 [] 0=true := by decide +kernel
theorem ready6 : Valid (prior 6) := extend 5 ready5 excludes5

private theorem excludes6 : walk (prior 6) (width 6-1) 6 [] 0=true := by decide +kernel
theorem ready7 : Valid (prior 7) := extend 6 ready6 excludes6

private theorem excludes7 : walk (prior 7) (width 7-1) 7 [] 0=true := by decide +kernel
theorem ready8 : Valid (prior 8) := extend 7 ready7 excludes7

private theorem excludes8 : walk (prior 8) (width 8-1) 8 [] 0=true := by decide +kernel
theorem ready9 : Valid (prior 9) := extend 8 ready8 excludes8

private theorem excludes9 : walk (prior 9) (width 9-1) 9 [] 0=true := by decide +kernel
theorem ready10 : Valid (prior 10) := extend 9 ready9 excludes9

private theorem excludes10 : walk (prior 10) (width 10-1) 10 [] 0=true := by decide +kernel
theorem ready11 : Valid (prior 11) := extend 10 ready10 excludes10

private theorem excludes11 : walk (prior 11) (width 11-1) 11 [] 0=true := by decide +kernel
theorem ready12 : Valid (prior 12) := extend 11 ready11 excludes11

private theorem excludes12 : walk (prior 12) (width 12-1) 12 [] 0=true := by decide +kernel
theorem ready13 : Valid (prior 13) := extend 12 ready12 excludes12

private theorem excludes13 : walk (prior 13) (width 13-1) 13 [] 0=true := by decide +kernel
theorem ready14 : Valid (prior 14) := extend 13 ready13 excludes13

private theorem excludes14 : walk (prior 14) (width 14-1) 14 [] 0=true := by decide +kernel
theorem ready15 : Valid (prior 15) := extend 14 ready14 excludes14

private theorem excludes15 : walk (prior 15) (width 15-1) 15 [] 0=true := by decide +kernel
theorem ready16 : Valid (prior 16) := extend 15 ready15 excludes15

private theorem excludes16 : walk (prior 16) (width 16-1) 16 [] 0=true := by decide +kernel
theorem ready17 : Valid (prior 17) := extend 16 ready16 excludes16

private theorem excludes17 : walk (prior 17) (width 17-1) 17 [] 0=true := by decide +kernel
theorem ready18 : Valid (prior 18) := extend 17 ready17 excludes17

private theorem excludes18 : walk (prior 18) (width 18-1) 18 [] 0=true := by decide +kernel
theorem ready19 : Valid (prior 19) := extend 18 ready18 excludes18

private theorem excludes19 : walk (prior 19) (width 19-1) 19 [] 0=true := by decide +kernel
theorem ready20 : Valid (prior 20) := extend 19 ready19 excludes19

private theorem excludes20 : walk (prior 20) (width 20-1) 20 [] 0=true := by decide +kernel
theorem ready21 : Valid (prior 21) := extend 20 ready20 excludes20

#print axioms ready21
end Erdos142Wagstaff
