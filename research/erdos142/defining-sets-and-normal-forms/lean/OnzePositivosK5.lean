import OnzePositivosK5P00
import OnzePositivosK5P01
import OnzePositivosK5P02
import OnzePositivosK5P03
import OnzePositivosK5P04
import OnzePositivosK5P05
namespace OnzePositivosK5
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x40180402a000401090 0 30 [0x42c59c6c02a616e014d1] := (split_completions 0x40180402a000401090 0x0 30 [0x42c59c6c02a616e014d1] 49 OnzePositivosK5P00.certify (split_completions 0x40180402a000401090 0x2000000000000 30 [0x42c59c6c02a616e014d1] 97 OnzePositivosK5P01.certify (split_completions 0x40180402a000401090 0x2000000000002000000000000 30 [0x42c59c6c02a616e014d1] 42 OnzePositivosK5P02.certify (split_completions 0x40180402a000401090 0x2000000000002040000000000 30 [0x42c59c6c02a616e014d1] 5 OnzePositivosK5P03.certify (split_completions 0x40180402a000401090 0x2000000000002040000000020 30 [0x42c59c6c02a616e014d1] 34 OnzePositivosK5P04.certify OnzePositivosK5P05.certify)))))
def core := decoded 0x40180402a000401090
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0x42c59c6c02a616e014d1] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0x42c59c6c02a616e014d1
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0x42c59c6c02a616e014d1) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK5
