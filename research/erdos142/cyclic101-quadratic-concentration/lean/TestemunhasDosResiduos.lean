import ExemploDosQuadrados22
import ExemploDosQuadrados23
import ExemploDosQuadrados24
import ExemploDosQuadrados25
import MaximoDoQuarto
import SeisFormasDoQuarto
namespace Erdos142QuarterAtlas
open Erdos142Reduction Erdos142DenseHalves Erdos142SquareExamples Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 6000000

theorem exact_quarter : IsGreatest {n : ℕ | ∃ A : Finset K,A⊆quarter ∧ Free A ∧ A.card=n} 15 := by
  constructor
  · refine ⟨decoded 158634644243347555334146293794,by decide +kernel,decode_free (by decide +kernel),by decide +kernel⟩
  · rintro n ⟨A,h,f,rfl⟩
    simpa only [inter_eq_right.mpr h] using quarter_le_fifteen A f

#print axioms exact_quarter
end Erdos142QuarterAtlas
