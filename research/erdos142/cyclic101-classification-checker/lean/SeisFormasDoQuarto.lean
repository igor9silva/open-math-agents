import SeisCortesDoQuarto00
import SeisCortesDoQuarto01
import SeisCortesDoQuarto02
import SeisCortesDoQuarto03
import SeisCortesDoQuarto04
import SeisCortesDoQuarto05
import SeisCortesDoQuarto06
import SeisCortesDoQuarto07
namespace Erdos142QuarterAtlas
open Erdos142DenseHalves Erdos142Reduction
set_option maxHeartbeats 3000000

theorem all_six_rows (p : Fin 32) : orbitInclusive 20 5 p.val [true] masks15 := by
  obtain ⟨p,hp⟩:=p
  change orbitInclusive 20 5 p [true] masks15
  interval_cases p
  · exact sixSlice0
  · exact sixSlice1
  · exact sixSlice2
  · exact sixSlice3
  · exact sixSlice4
  · exact sixSlice5
  · exact sixSlice6
  · exact sixSlice7
  · exact sixSlice8
  · exact sixSlice9
  · exact sixSlice10
  · exact sixSlice11
  · exact sixSlice12
  · exact sixSlice13
  · exact sixSlice14
  · exact sixSlice15
  · exact sixSlice16
  · exact sixSlice17
  · exact sixSlice18
  · exact sixSlice19
  · exact sixSlice20
  · exact sixSlice21
  · exact sixSlice22
  · exact sixSlice23
  · exact sixSlice24
  · exact sixSlice25
  · exact sixSlice26
  · exact sixSlice27
  · exact sixSlice28
  · exact sixSlice29
  · exact sixSlice30
  · exact sixSlice31

theorem every_heavy_quarter (A : Finset K) (safe : Free A) (many : 15≤(quarter∩A).card) :
    ∃ m∈masks15,∃ B : Finset K,B.card=A.card ∧ Free B ∧ core m⊆B :=
  reduce_six (k:=20) (b:=5) rfl all_six_rows A safe many

#print axioms every_heavy_quarter
end Erdos142QuarterAtlas
