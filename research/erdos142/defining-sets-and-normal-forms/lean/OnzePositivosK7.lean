import OnzePositivosK7P00
import OnzePositivosK7P01
import OnzePositivosK7P02
import OnzePositivosK7P03
import OnzePositivosK7P04
import OnzePositivosK7P05
import OnzePositivosK7P06
import OnzePositivosK7P07
import OnzePositivosK7P08
import OnzePositivosK7P09
import OnzePositivosK7P10
import OnzePositivosK7P11
import OnzePositivosK7P12
namespace OnzePositivosK7
open Finset Erdos142Reduction Erdos142Packed Erdos142CoreExtensions Erdos142SquareExamples
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem root : CompletionList 0x2020120800060008007 0 30 [0x826a0368c5016629c347] := (split_completions 0x2020120800060008007 0x0 30 [0x826a0368c5016629c347] 62 (split_completions 0x2024120800060008007 0x0 30 [0x826a0368c5016629c347] 89 OnzePositivosK7P00.certify (split_completions 0x2024120800060008007 0x20000000000000000000000 30 [0x826a0368c5016629c347] 14 OnzePositivosK7P01.certify (split_completions 0x2024120800060008007 0x20000000000000000004000 30 [0x826a0368c5016629c347] 12 OnzePositivosK7P02.certify (split_completions 0x2024120800060008007 0x20000000000000000005000 30 [0x826a0368c5016629c347] 18 OnzePositivosK7P03.certify OnzePositivosK7P04.certify)))) (split_completions 0x2020120800060008007 0x4000000000000000 30 [0x826a0368c5016629c347] 12 (split_completions 0x2020120800060009007 0x4000000000000000 30 [0x826a0368c5016629c347] 78 OnzePositivosK7P05.certify (split_completions 0x2020120800060009007 0x40004000000000000000 30 [0x826a0368c5016629c347] 95 OnzePositivosK7P06.certify OnzePositivosK7P07.certify)) (split_completions 0x2020120800060008007 0x4000000000001000 30 [0x826a0368c5016629c347] 18 (split_completions 0x2020120800060048007 0x4000000000001000 30 [0x826a0368c5016629c347] 7 OnzePositivosK7P08.certify OnzePositivosK7P09.certify) (split_completions 0x2020120800060008007 0x4000000000041000 30 [0x826a0368c5016629c347] 19 OnzePositivosK7P10.certify (split_completions 0x2020120800060008007 0x40000000000c1000 30 [0x826a0368c5016629c347] 23 OnzePositivosK7P11.certify OnzePositivosK7P12.certify)))))
def core := decoded 0x2020120800060008007
theorem classify (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    ∃ w∈([0x826a0368c5016629c347] : List ℕ),A=decoded w := positive_completions root safe inside (by omega)
#print axioms classify
def solution := decoded 0x826a0368c5016629c347
theorem concrete : core.card=11 ∧ core⊆solution ∧ solution.card=31 := by decide +kernel
theorem admissible : Free solution := decode_free (w:=0x826a0368c5016629c347) (by decide +kernel)
theorem unique (A : Finset G) (safe : Free A) (inside : core ⊆ A) (large : 31≤A.card) :
    A=solution := by
  obtain ⟨w,hw,eq⟩:=classify A safe inside large
  simp only [List.mem_singleton] at hw
  simpa only [solution,hw] using eq
#print axioms unique
#print axioms concrete
#print axioms admissible
end OnzePositivosK7
