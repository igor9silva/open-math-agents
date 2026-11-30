import ExemplosEmPalavras101
namespace Erdos142SquareExamples
open Finset Erdos142Reduction Erdos142DenseHalves
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

def witness22 := decoded 1465918440484649908455559271971
theorem square_witness22 : Free witness22 ∧ witness22.card=31 ∧ 22≤(half∩witness22).card := by
  refine ⟨decode_free (by decide +kernel : clean 1465918440484649908455559271971),by decide +kernel,by decide +kernel⟩
#print axioms square_witness22
end Erdos142SquareExamples
