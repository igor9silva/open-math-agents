import OnzePositivosK4P00
import OnzePositivosK4P01
import OnzePositivosK4P02
import OnzePositivosK4P03
import OnzePositivosK4P04
import OnzePositivosK4P05
namespace OnzePositivosK4
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x2841c44000100001080 0 30 [0x42c59c6c00a716e014d1] := (split_completions 0x2841c44000100001080 0x0 30 [0x42c59c6c00a716e014d1] 75 OnzePositivosK4P00.certify (split_completions 0x2841c44000100001080 0x8000000000000000000 30 [0x42c59c6c00a716e014d1] 84 OnzePositivosK4P01.certify (split_completions 0x2841c44000100001080 0x1008000000000000000000 30 [0x42c59c6c00a716e014d1] 89 OnzePositivosK4P02.certify (split_completions 0x2841c44000100001080 0x21008000000000000000000 30 [0x42c59c6c00a716e014d1] 100 OnzePositivosK4P03.certify (split_completions 0x2841c44000100001080 0x10021008000000000000000000 30 [0x42c59c6c00a716e014d1] 51 OnzePositivosK4P04.certify OnzePositivosK4P05.certify)))))
def core := decoded 0x2841c44000100001080
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0x42c59c6c00a716e014d1] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0x42c59c6c00a716e014d1
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0x42c59c6c00a716e014d1) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK4
