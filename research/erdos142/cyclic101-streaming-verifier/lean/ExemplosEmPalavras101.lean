import MetadeDensaModulo101

namespace Erdos142SquareExamples
open Finset Erdos142Reduction Erdos142DenseHalves
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def decoded (w : ℕ) : Finset K := univ.filter (fun x : K => w.testBit x.val)
def clean (w : ℕ) : Prop := ∀ a d : K,d≠0 →
  ¬(w.testBit a.val=true ∧ w.testBit (a+d).val=true ∧ w.testBit (a+2*d).val=true ∧ w.testBit (a+3*d).val=true)
instance (w : ℕ) : Decidable (clean w) := by unfold clean;infer_instance

theorem decode_free {w : ℕ} (h : clean w) : Free (decoded w) := by
  simpa [Free,decoded,clean] using h

theorem half_is_squares : ∀ x : K,x∈half ↔ ∃ r : K,r≠0 ∧ r^2=x := by decide +kernel
theorem quarter_is_fourth_powers : ∀ x : K,x∈quarter ↔ ∃ r : K,r≠0 ∧ r^4=x := by decide +kernel

#print axioms decode_free
end Erdos142SquareExamples
