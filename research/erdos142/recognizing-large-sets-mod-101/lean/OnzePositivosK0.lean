import OnzePositivosK0P00
import OnzePositivosK0P01
import OnzePositivosK0P02
import OnzePositivosK0P03
namespace OnzePositivosK0
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x800062100028024402 0 30 [0x9a8016a74412b06e587] := (split_completions 0x800062100028024402 0x0 30 [0x9a8016a74412b06e587] 78 OnzePositivosK0P00.certify (split_completions 0x800062100028024402 0x40000000000000000000 30 [0x9a8016a74412b06e587] 52 OnzePositivosK0P01.certify (split_completions 0x800062100028024402 0x40000010000000000000 30 [0x9a8016a74412b06e587] 13 OnzePositivosK0P02.certify OnzePositivosK0P03.certify)))
def core := decoded 0x800062100028024402
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0x9a8016a74412b06e587] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0x9a8016a74412b06e587
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0x9a8016a74412b06e587) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK0
