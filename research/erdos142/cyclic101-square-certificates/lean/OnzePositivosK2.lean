import OnzePositivosK2P00
import OnzePositivosK2P01
import OnzePositivosK2P02
import OnzePositivosK2P03
import OnzePositivosK2P04
import OnzePositivosK2P05
import OnzePositivosK2P06
namespace OnzePositivosK2
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x2404008020c2203 0 30 [0xa2a4760ed08266c2343] := (split_completions 0x2404008020c2203 0x0 30 [0xa2a4760ed08266c2343] 16 OnzePositivosK2P00.certify (split_completions 0x2404008020c2203 0x10000 30 [0xa2a4760ed08266c2343] 53 (split_completions 0x2604008020c2203 0x10000 30 [0xa2a4760ed08266c2343] 4 OnzePositivosK2P01.certify OnzePositivosK2P02.certify) (split_completions 0x2404008020c2203 0x20000000010000 30 [0xa2a4760ed08266c2343] 56 OnzePositivosK2P03.certify (split_completions 0x2404008020c2203 0x120000000010000 30 [0xa2a4760ed08266c2343] 3 OnzePositivosK2P04.certify (split_completions 0x2404008020c2203 0x120000000010008 30 [0xa2a4760ed08266c2343] 62 OnzePositivosK2P05.certify OnzePositivosK2P06.certify)))))
def core := decoded 0x2404008020c2203
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0xa2a4760ed08266c2343] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0xa2a4760ed08266c2343
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0xa2a4760ed08266c2343) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK2
