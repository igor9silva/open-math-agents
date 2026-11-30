import LimiteDoQuarto00
import LimiteDoQuarto01
import LimiteDoQuarto02
import LimiteDoQuarto03
import LimiteDoQuarto04
import LimiteDoQuarto05
import LimiteDoQuarto06
import LimiteDoQuarto07

namespace Erdos142QuarterAtlas
open Erdos142Reduction Erdos142DenseHalves
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000000

theorem all_quarter_assignments (p : Fin 32) : page 20 5 p.val=0 := by
  obtain ⟨p,hp⟩:=p
  change page 20 5 p=0
  interval_cases p
  · exact quarterSlice0
  · exact quarterSlice1
  · exact quarterSlice2
  · exact quarterSlice3
  · exact quarterSlice4
  · exact quarterSlice5
  · exact quarterSlice6
  · exact quarterSlice7
  · exact quarterSlice8
  · exact quarterSlice9
  · exact quarterSlice10
  · exact quarterSlice11
  · exact quarterSlice12
  · exact quarterSlice13
  · exact quarterSlice14
  · exact quarterSlice15
  · exact quarterSlice16
  · exact quarterSlice17
  · exact quarterSlice18
  · exact quarterSlice19
  · exact quarterSlice20
  · exact quarterSlice21
  · exact quarterSlice22
  · exact quarterSlice23
  · exact quarterSlice24
  · exact quarterSlice25
  · exact quarterSlice26
  · exact quarterSlice27
  · exact quarterSlice28
  · exact quarterSlice29
  · exact quarterSlice30
  · exact quarterSlice31

theorem quarter_le_fifteen (A : Finset K) (safe : Free A) : (quarter∩A).card≤15 := by
  exact cap_of_pages (k:=20) (b:=5) rfl all_quarter_assignments A safe

#print axioms quarter_le_fifteen
end Erdos142QuarterAtlas
