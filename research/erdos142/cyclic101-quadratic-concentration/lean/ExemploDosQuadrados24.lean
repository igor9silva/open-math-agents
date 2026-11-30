import ExemplosEmPalavras101
namespace Erdos142SquareExamples
open Finset Erdos142Reduction Erdos142DenseHalves
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

def witness24 := decoded 1517873248535792940963140298242
theorem square_witness24 : Free witness24 ∧ witness24.card=30 ∧ 24≤(half∩witness24).card := by
  refine ⟨decode_free (by decide +kernel : clean 1517873248535792940963140298242),by decide +kernel,by decide +kernel⟩
#print axioms square_witness24
end Erdos142SquareExamples
