import OnzePositivosK9P00
import OnzePositivosK9P01
import OnzePositivosK9P02
import OnzePositivosK9P03
import OnzePositivosK9P04
namespace OnzePositivosK9
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x8000060450040084204 0 30 [0x8a6a036845016629c347] := (split_completions 0x8000060450040084204 0x0 30 [0x8a6a036845016629c347] 59 OnzePositivosK9P00.certify (split_completions 0x8000060450040084204 0x800000000000000 30 [0x8a6a036845016629c347] 29 OnzePositivosK9P01.certify (split_completions 0x8000060450040084204 0x800000020000000 30 [0x8a6a036845016629c347] 11 OnzePositivosK9P02.certify (split_completions 0x8000060450040084204 0x800000020000800 30 [0x8a6a036845016629c347] 13 OnzePositivosK9P03.certify OnzePositivosK9P04.certify))))
def core := decoded 0x8000060450040084204
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0x8a6a036845016629c347] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0x8a6a036845016629c347
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0x8a6a036845016629c347) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK9
