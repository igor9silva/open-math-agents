import CincoNucleosQuadraticosK1279737P00
namespace CincoNucleosQuadraticosK1279737
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x8191c0000110001000000022 0 30 [0xd81d1c00201108d1440d46823] := CincoNucleosQuadraticosK1279737P00.certify
def core := decoded 0x8191c0000110001000000022
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0xd81d1c00201108d1440d46823] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0xd81d1c00201108d1440d46823
theorem concrete : core.card=12 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0xd81d1c00201108d1440d46823) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end CincoNucleosQuadraticosK1279737
