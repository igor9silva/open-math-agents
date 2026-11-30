import OnzePositivosK10P00
import OnzePositivosK10P01
import OnzePositivosK10P02
import OnzePositivosK10P03
import OnzePositivosK10P04
import OnzePositivosK10P05
namespace OnzePositivosK10
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x82080108600100004003 0 30 [0x8a6a0368e5012621c347] := (split_completions 0x82080108600100004003 0x0 30 [0x8a6a0368e5012621c347] 70 OnzePositivosK10P00.certify (split_completions 0x82080108600100004003 0x400000000000000000 30 [0x8a6a0368e5012621c347] 19 OnzePositivosK10P01.certify (split_completions 0x82080108600100004003 0x400000000000080000 30 [0x8a6a0368e5012621c347] 54 OnzePositivosK10P02.certify (split_completions 0x82080108600100004003 0x400040000000080000 30 [0x8a6a0368e5012621c347] 25 OnzePositivosK10P03.certify (split_completions 0x82080108600100004003 0x400040000002080000 30 [0x8a6a0368e5012621c347] 3 OnzePositivosK10P04.certify OnzePositivosK10P05.certify)))))
def core := decoded 0x82080108600100004003
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0x8a6a0368e5012621c347] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0x8a6a0368e5012621c347
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0x8a6a0368e5012621c347) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK10
