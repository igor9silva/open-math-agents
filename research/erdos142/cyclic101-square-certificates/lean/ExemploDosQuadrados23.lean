import ExemplosEmPalavras101
namespace Erdos142SquareExamples
open Finset Erdos142Reduction Erdos142DenseHalves
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

def witness23 := decoded 693717602332289059242316767834
theorem square_witness23 : Free witness23 ∧ witness23.card=30 ∧ 23≤(half∩witness23).card := by
  refine ⟨decode_free (by decide +kernel : clean 693717602332289059242316767834),by decide +kernel,by decide +kernel⟩
#print axioms square_witness23
end Erdos142SquareExamples
