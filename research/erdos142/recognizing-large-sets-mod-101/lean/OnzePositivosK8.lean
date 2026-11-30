import OnzePositivosK8P00
import OnzePositivosK8P01
import OnzePositivosK8P02
import OnzePositivosK8P03
import OnzePositivosK8P04
namespace OnzePositivosK8
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x2000408000166004006 0 30 [0x826a0768c50166294347] := (split_completions 0x2000408000166004006 0x0 30 [0x826a0768c50166294347] 33 OnzePositivosK8P00.certify (split_completions 0x2000408000166004006 0x200000000 30 [0x826a0768c50166294347] 54 OnzePositivosK8P01.certify (split_completions 0x2000408000166004006 0x40000200000000 30 [0x826a0768c50166294347] 72 OnzePositivosK8P02.certify (split_completions 0x2000408000166004006 0x1000040000200000000 30 [0x826a0768c50166294347] 18 OnzePositivosK8P03.certify OnzePositivosK8P04.certify))))
def core := decoded 0x2000408000166004006
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0x826a0768c50166294347] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0x826a0768c50166294347
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0x826a0768c50166294347) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK8
