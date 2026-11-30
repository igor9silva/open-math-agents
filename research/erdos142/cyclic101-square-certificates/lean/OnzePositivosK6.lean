import OnzePositivosK6P00
import OnzePositivosK6P01
import OnzePositivosK6P02
import OnzePositivosK6P03
import OnzePositivosK6P04
import OnzePositivosK6P05
import OnzePositivosK6P06
import OnzePositivosK6P07
namespace OnzePositivosK6
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x400102002002204200a2 0 30 [0x704502906416e24e41b7] := (split_completions 0x400102002002204200a2 0x0 30 [0x704502906416e24e41b7] 11 OnzePositivosK6P00.certify (split_completions 0x400102002002204200a2 0x800 30 [0x704502906416e24e41b7] 98 OnzePositivosK6P01.certify (split_completions 0x400102002002204200a2 0x4000000000000000000000800 30 [0x704502906416e24e41b7] 77 OnzePositivosK6P02.certify (split_completions 0x400102002002204200a2 0x4000020000000000000000800 30 [0x704502906416e24e41b7] 91 OnzePositivosK6P03.certify (split_completions 0x400102002002204200a2 0x4080020000000000000000800 30 [0x704502906416e24e41b7] 35 OnzePositivosK6P04.certify (split_completions 0x400102002002204200a2 0x4080020000000000800000800 30 [0x704502906416e24e41b7] 96 OnzePositivosK6P05.certify (split_completions 0x400102002002204200a2 0x5080020000000000800000800 30 [0x704502906416e24e41b7] 62 OnzePositivosK6P06.certify OnzePositivosK6P07.certify)))))))
def core := decoded 0x400102002002204200a2
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0x704502906416e24e41b7] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0x704502906416e24e41b7
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0x704502906416e24e41b7) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK6
