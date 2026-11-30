import OnzePositivosK12P00
import OnzePositivosK12P01
import OnzePositivosK12P02
import OnzePositivosK12P03
import OnzePositivosK12P04
import OnzePositivosK12P05
namespace OnzePositivosK12
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0xc0002001031081004002 0 30 [0xd8396a210b12e1116047] := (split_completions 0xc0002001031081004002 0x0 30 [0xd8396a210b12e1116047] 7 OnzePositivosK12P00.certify (split_completions 0xc0002001031081004002 0x80 30 [0xd8396a210b12e1116047] 74 OnzePositivosK12P01.certify (split_completions 0xc0002001031081004002 0x4000000000000000080 30 [0xd8396a210b12e1116047] 3 OnzePositivosK12P02.certify (split_completions 0xc0002001031081004002 0x4000000000000000088 30 [0xd8396a210b12e1116047] 76 OnzePositivosK12P03.certify (split_completions 0xc0002001031081004002 0x14000000000000000088 30 [0xd8396a210b12e1116047] 58 OnzePositivosK12P04.certify OnzePositivosK12P05.certify)))))
def core := decoded 0xc0002001031081004002
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0xd8396a210b12e1116047] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0xd8396a210b12e1116047
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0xd8396a210b12e1116047) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK12
