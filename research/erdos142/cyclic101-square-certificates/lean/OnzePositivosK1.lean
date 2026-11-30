import OnzePositivosK1P00
import OnzePositivosK1P01
import OnzePositivosK1P02
import OnzePositivosK1P03
import OnzePositivosK1P04
import OnzePositivosK1P05
namespace OnzePositivosK1
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x800018010010000a582 0 30 [0x9a801ca74412b06e587] := (split_completions 0x800018010010000a582 0x0 30 [0x9a801ca74412b06e587] 99 OnzePositivosK1P00.certify (split_completions 0x800018010010000a582 0x8000000000000000000000000 30 [0x9a801ca74412b06e587] 57 OnzePositivosK1P01.certify (split_completions 0x800018010010000a582 0x8000000000200000000000000 30 [0x9a801ca74412b06e587] 46 OnzePositivosK1P02.certify (split_completions 0x800018010010000a582 0x8000000000200400000000000 30 [0x9a801ca74412b06e587] 64 OnzePositivosK1P03.certify (split_completions 0x800018010010000a582 0x8000000010200400000000000 30 [0x9a801ca74412b06e587] 69 OnzePositivosK1P04.certify OnzePositivosK1P05.certify)))))
def core := decoded 0x800018010010000a582
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0x9a801ca74412b06e587] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0x9a801ca74412b06e587
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0x9a801ca74412b06e587) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK1
