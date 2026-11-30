import OnzePositivosK15P00
import OnzePositivosK15P01
import OnzePositivosK15P02
import OnzePositivosK15P03
namespace OnzePositivosK15
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x8010020002a00841201 0 30 [0x15941d220813b60e41703] := (split_completions 0x8010020002a00841201 0x0 30 [0x15941d220813b60e41703] 38 OnzePositivosK15P00.certify (split_completions 0x8010020002a00841201 0x4000000000 30 [0x15941d220813b60e41703] 95 OnzePositivosK15P01.certify (split_completions 0x8010020002a00841201 0x800000000000004000000000 30 [0x15941d220813b60e41703] 7 OnzePositivosK15P02.certify OnzePositivosK15P03.certify)))
def core := decoded 0x8010020002a00841201
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0x15941d220813b60e41703] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0x15941d220813b60e41703
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0x15941d220813b60e41703) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK15
