import OnzePositivosK3P00
import OnzePositivosK3P01
import OnzePositivosK3P02
import OnzePositivosK3P03
import OnzePositivosK3P04
namespace OnzePositivosK3
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x1840020100401491 0 30 [0x42c59c6802a716e014d1] := (split_completions 0x1840020100401491 0x0 30 [0x42c59c6802a716e014d1] 37 OnzePositivosK3P00.certify (split_completions 0x1840020100401491 0x2000000000 30 [0x42c59c6802a716e014d1] 49 OnzePositivosK3P01.certify (split_completions 0x1840020100401491 0x2002000000000 30 [0x42c59c6802a716e014d1] 83 OnzePositivosK3P02.certify (split_completions 0x1840020100401491 0x800000002002000000000 30 [0x42c59c6802a716e014d1] 25 OnzePositivosK3P03.certify OnzePositivosK3P04.certify))))
def core := decoded 0x1840020100401491
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0x42c59c6802a716e014d1] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0x42c59c6802a716e014d1
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0x42c59c6802a716e014d1) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK3
