import OnzePositivosK11P00
import OnzePositivosK11P01
import OnzePositivosK11P02
import OnzePositivosK11P03
namespace OnzePositivosK11
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x80000404005222040101 0 30 [0xa0056e150152e285c517] := (split_completions 0x80000404005222040101 0x0 30 [0xa0056e150152e285c517] 81 OnzePositivosK11P00.certify (split_completions 0x80000404005222040101 0x200000000000000000000 30 [0xa0056e150152e285c517] 55 OnzePositivosK11P01.certify (split_completions 0x80000404005222040101 0x200000080000000000000 30 [0xa0056e150152e285c517] 61 OnzePositivosK11P02.certify OnzePositivosK11P03.certify)))
def core := decoded 0x80000404005222040101
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0xa0056e150152e285c517] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0xa0056e150152e285c517
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0xa0056e150152e285c517) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK11
