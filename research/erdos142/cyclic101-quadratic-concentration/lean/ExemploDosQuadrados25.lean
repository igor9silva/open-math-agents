import ExemplosEmPalavras101
namespace Erdos142SquareExamples
open Finset Erdos142Reduction Erdos142DenseHalves
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

def witness25 := decoded 554814370299619478921356197943
theorem square_witness25 : Free witness25 ∧ witness25.card=29 ∧ 25≤(half∩witness25).card := by
  refine ⟨decode_free (by decide +kernel : clean 554814370299619478921356197943),by decide +kernel,by decide +kernel⟩
#print axioms square_witness25
end Erdos142SquareExamples
